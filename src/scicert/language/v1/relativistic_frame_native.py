"""Owned native checker for a selected flat relativistic chart report."""

from collections.abc import Mapping
from pathlib import Path

from scicert.core.budget import Budget, Limits
from scicert.core.codec import raw_digest
from scicert.core.errors import require
from scicert.core.lean_bridge import LeanInstallation
from scicert.core.lean_source import SourceLines, byte_source, kernel_decision
from scicert.core.owned_kernel import check_owned_source
from scicert.core.owned_library import ordered_imports
from scicert.numerics import relativistic_frame

from .scientific import bind_source


MODULE = "SciCert.Dynamics.RelativisticFrameSource"
NAMESPACE = "SciCertRelativisticFrameInput"
METHODS = [
    "SciCert.Wire.Grammar.decoder_sound", "SciCert.Wire.Fields.decodeBytes_sound",
    MODULE + ".replay",
]
INPUTS = [NAMESPACE + ".original_chart_transport"]
MAX_DOCUMENT_BYTES = 250_000


def render_relativistic_frame_proof(source, request, *, adopted_source_sha256, adopted_request_sha256,
                                    attachments, binding, budget=None):
    """Bind approved source and wire bytes before rendering the owned replay theorem."""
    budget = budget or Budget()
    require(type(source) is bytes and raw_digest(source) == adopted_source_sha256,
            "NATIVE_RELATIVITY_SOURCE_PIN")
    require(type(request) is bytes and raw_digest(request) == adopted_request_sha256,
            "NATIVE_RELATIVITY_REQUEST_PIN")
    require(isinstance(attachments, Mapping), "NATIVE_RELATIVITY_ATTACHMENTS")
    admitted = bind_source(source).binding(binding)
    require(admitted.profile == "dynamics.relativistic_frame", "NATIVE_RELATIVITY_PROFILE")
    require(admitted.value["request_digest"] == adopted_request_sha256, "NATIVE_RELATIVITY_REQUEST_PIN")
    packet_sha256 = admitted.value["packet_digest"]
    packet = attachments.get(packet_sha256)
    require(type(packet) is bytes and raw_digest(packet) == packet_sha256, "NATIVE_RELATIVITY_PACKET_PIN")
    require(len(request) <= MAX_DOCUMENT_BYTES and len(packet) <= MAX_DOCUMENT_BYTES
            and len(source) + len(request) + len(packet) <= budget.limits.bytes, "BYTE_LIMIT")
    checked = admitted.verify(request=request, attachments={packet_sha256: packet})["relativistic_frame"]
    require(checked["format"] == relativistic_frame.GRAPH_RESULT, "NATIVE_RELATIVITY_GRAPH_REQUIRED")

    obligation = f'replay "{adopted_request_sha256}" originalRequest originalPacket = some ()'
    lines = SourceLines(budget.limits.bytes)
    lines.extend([
        f"import {MODULE}",
        "set_option maxRecDepth 40000",
        "set_option maxHeartbeats 10000000",
        f"namespace {NAMESPACE}",
        f"open {MODULE}",
        f"def originalRequest : List UInt8 := {byte_source(request)}",
        f"def originalPacket : List UInt8 := {byte_source(packet)}",
        f"theorem original_chart_transport : {obligation} := "
        + kernel_decision(obligation, "NATIVE_RELATIVITY_WIRE_REPLAY"),
        "#print axioms original_chart_transport",
        f"end {NAMESPACE}",
    ])
    return lines.source(), checked


def certify_relativistic_frame(source, request, *, adopted_source_sha256, adopted_request_sha256,
                               attachments, binding, installation, proof_path, budget=None):
    """Check the original graph report in the independently approved Lean environment."""
    from scicert.packages import catalog, dynamics

    require(isinstance(installation, LeanInstallation), "NATIVE_RELATIVITY_BACKEND")
    budget = budget or Budget(Limits(seconds=installation.timeout))
    proof, checked = render_relativistic_frame_proof(
        source, request, adopted_source_sha256=adopted_source_sha256, adopted_request_sha256=adopted_request_sha256,
        attachments=attachments, binding=binding, budget=budget,
    )
    result = check_owned_source(
        installation, ordered_imports(installation, [MODULE], budget), METHODS, INPUTS, proof, proof_path, budget,
        helpers=[Path(__file__), *(Path(module.__file__) for module in (relativistic_frame, catalog, dynamics))],
        source_limit=budget.limits.bytes,
    )
    return {
        "format": "scicert-native-relativistic-chart-transport/1",
        "source_sha256": adopted_source_sha256,
        "binding": binding,
        "frame_transport": checked,
        "native": result,
        "kernel_checked": True,
        "physical_qualification_established": False,
        "empirical_qualification_established": False,
    }
