"""Prepare the common original matrix and stability witness for solver intake."""

from ..core.budget import Budget
from ..core.codec import decode, raw_digest
from ..core.errors import require
from ..numerics.rational import format_q
from .solver_intake import _requested_enclosures, _selected_certificate


PROOF_INPUT = "scicert-original-solver-witness-proof-input/1"


def _preconditioner_original(declared, raw, limits):
    if declared is None:
        require(raw is None, "SOLVER_WITNESS_PRECONDITIONER")
        return {"status": "UNDECLARED"}
    if raw is None:
        return {"status": "ORIGINAL_PENDING", "declaration": declared}
    require(type(raw) is bytes, "SOLVER_WITNESS_PRECONDITIONER")
    require(0 < len(raw) <= limits.bytes, "BYTE_LIMIT")
    require(raw_digest(raw) == declared["digest"], "SOLVER_WITNESS_PRECONDITIONER")
    return {"status": "ORIGINAL_BOUND", "declaration": declared}


def prepare_solver_witness(selection_raw, packet_raw, request_raw, *, adopted_digest,
                           preconditioner_raw=None, budget=None):
    """Export the exact checked witness without promoting producer attestations."""
    budget = budget or Budget()
    limits = budget.limits
    selection, certificate = _selected_certificate(selection_raw, packet_raw, request_raw, adopted_digest, budget)
    claim = certificate.claim()
    packet = decode(certificate.document, limits)
    checked = certificate.outcome()
    coordinates, quantity = _requested_enclosures(certificate, budget)
    preconditioner = _preconditioner_original(packet["preconditioner"], preconditioner_raw, limits)
    arithmetic = checked.get("arithmetic", packet["arithmetic"])
    required_intakes = ["GEOLEAN-IN-W41-A01"]
    if arithmetic["outward_rounding"] != "not-required":
        required_intakes.append("GEOLEAN-IN-W41-A02")
    return {
        "format": PROOF_INPUT,
        "selection_sha256": adopted_digest,
        "originals": {name: selection[name] for name in ("packet_sha256", "request_sha256")},
        "original_claim": claim,
        "claim_sha256": certificate.claim_sha256,
        "residual": {**packet["residual"], "squared": checked["residual_squared"]},
        "stability": packet["stability"],
        "inverse_check": checked["inverse_evidence"],
        "algebraic_error_norm": checked["error_norm"],
        "arithmetic": arithmetic,
        "preconditioner": preconditioner,
        "derived_radius": format_q(certificate.algebraic_radius),
        "requested_radius": format_q(certificate.requested_radius),
        "requested_coordinates": coordinates,
        "requested_quantity": quantity,
        "unresolved_channels": checked["unresolved_channels"],
        "numerical_resource_use": checked["resource_use"],
        "formal_intakes": required_intakes,
        "support_theorems": ["GeoLean.General.SolverReplay.replay_sound", "SciCert.SolverInput.numerical_bound"],
        "formal_result_established": False,
        "producer_preconditioning_established": False,
    }
