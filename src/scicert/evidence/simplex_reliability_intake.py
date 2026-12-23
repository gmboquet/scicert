"""Prepare per-cell original FEM reliability inputs for GeoLean."""

from ..core.budget import Budget
from ..core.codec import canonical, decode, raw_digest
from ..core.errors import require
from ..numerics.fem_source import verify_certificate
from ..numerics.rational import format_q, rational
from ..numerics.rt0_moments import rt0_cell_moments


PROOF_INPUT = "scicert-fem-simplex-reliability-proof-input/1"
_DECLARATION = "GeoLean.FEM.Source.Wire.OriginalCertificate."


def prepare_simplex_reliability(packet_raw, request_raw, *, budget=None):
    """Check the exact source profile and retain the ordered original mesh."""
    budget = budget or Budget()
    require(type(packet_raw) is bytes and type(request_raw) is bytes, "SIMPLEX_RELIABILITY_ORIGINAL_BYTES")
    certificate = verify_certificate(packet_raw, requested_claim=request_raw, budget=budget)
    limits = budget.limits
    packet = decode(certificate.document, limits)
    model, witness = packet["model"], packet["witness"]
    bits = min(limits.input_integer_bits, 4096)
    diffusion = rational(model["diffusion"], bits)
    points = [[rational(entry, bits) for entry in point] for point in model["points"]]
    cells = []
    for index, vertex_ids in enumerate(model["cells"]):
        moments = rt0_cell_moments(
            [points[vertex] for vertex in vertex_ids],
            [rational(entry, bits) for entry in witness["flux_constants"][index]],
            rational(witness["flux_drifts"][index], bits),
            diffusion,
            [rational(entry, bits) for entry in witness["gradients"][index]],
            budget=budget,
        )
        cells.append({
            "cell": index,
            "vertex_ids": vertex_ids,
            "points": [model["points"][vertex] for vertex in vertex_ids],
            "load": model["loads"][index],
            "absolute_jacobian": format_q(moments.jacobian),
            "residual_squared": format_q(moments.residual_squared),
            "energy_majorant_squared": format_q(moments.energy_majorant_squared),
        })

    mates = witness["geometry"]["mates"]
    return {
        "format": PROOF_INPUT,
        "source_sha256": certificate.source_sha256,
        "request_sha256": raw_digest(request_raw),
        "model_sha256": raw_digest(canonical(model, limits)),
        "candidate_sha256": raw_digest(canonical(packet["candidate"], limits)),
        "dimension": certificate.dimension,
        "diffusion": model["diffusion"],
        "cells": cells,
        "boundary_facet_slots": [slot for slot, mate in enumerate(mates) if slot == mate],
        "interior_facet_slot_pairs": [[slot, mate] for slot, mate in enumerate(mates) if slot < mate],
        "finite_result": decode(certificate.numeric, limits),
        "formal": {
            "intake_task": "GEOLEAN-IN-W42-A02",
            "declarations": [_DECLARATION + name for name in (
                "supported_dimension", "realized_mesh_exact", "oracle_free_weak_solution",
                "computed_residual_bound",
            )],
            "premises": [
                "The realized mesh preserves cell and vertex order in the original independent request.",
                "The source, candidate and request reconstruct the same homogeneous Dirichlet problem and load.",
                "The original equilibrium and residual witness meets the checked and independently selected radius.",
            ],
            "formal_intake_complete": False,
            "continuum_error_established": False,
        },
    }
