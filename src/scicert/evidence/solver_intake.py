"""Prepare the original requested row-dominant solve for GeoLean intake."""

from fractions import Fraction

from ..core.budget import Budget
from ..core.codec import decode, raw_digest
from ..core.errors import require
from ..core.measures import q
from ..numerics.rational import format_q
from ..numerics.solver_source import verify_certificate
from .geolean_handoff_common import fields


SELECTION = "scicert-requested-solver-selection/1"
PROOF_INPUT = "scicert-requested-solver-proof-input/1"
_DOMINANCE = "symmetric-diagonal-dominance/v1"


def _selected_certificate(selection_raw, packet_raw, request_raw, adopted_digest, budget, *, native_source_limit=True):
    limits = budget.limits
    originals = (selection_raw, packet_raw, request_raw)
    require(all(type(raw) is bytes for raw in originals), "REQUESTED_SOLVER_ORIGINAL_BYTES")
    require(sum(map(len, originals)) <= limits.bytes, "BYTE_LIMIT")
    require(raw_digest(selection_raw) == adopted_digest, "REQUESTED_SOLVER_SELECTION")
    selection = fields(decode(selection_raw, limits), ("format", "packet_sha256", "request_sha256"),
                       "REQUESTED_SOLVER_SELECTION")
    require(selection == {
        "format": SELECTION, "packet_sha256": raw_digest(packet_raw), "request_sha256": raw_digest(request_raw),
    }, "REQUESTED_SOLVER_ORIGINAL_PIN")

    return selection, verify_certificate(packet_raw, requested_claim=request_raw, budget=budget,
                                        native_source_limit=native_source_limit)


def _requested_enclosures(certificate, budget):
    claim = certificate.claim()
    requested_radius = certificate.requested_radius

    def enclosure(center, radius):
        return {"lower": format_q(budget.fraction(center - radius)),
                "upper": format_q(budget.fraction(center + radius))}

    candidate = [q(value, budget) for value in claim["candidate"]]
    coordinate_enclosures = [enclosure(value, requested_radius) for value in candidate]
    quantity_enclosure = None
    if claim["qoi"] is not None:
        quantity = claim["qoi"]
        center = q(quantity["offset"], budget)
        weight_norm = Fraction(0)
        for raw_weight, coordinate in zip(quantity["weights"], candidate, strict=True):
            weight = q(raw_weight, budget)
            weight_norm = budget.fraction(weight_norm + abs(weight))
            center = budget.fraction(center + weight * coordinate)
        quantity_enclosure = enclosure(center, budget.fraction(weight_norm * requested_radius))

    return coordinate_enclosures, quantity_enclosure


def prepare_requested_solver_intake(selection_raw, packet_raw, request_raw, *, adopted_digest, budget=None):
    """Bind the exact original solve and independent request to one scoped theorem."""
    budget = budget or Budget()
    selection, certificate = _selected_certificate(selection_raw, packet_raw, request_raw, adopted_digest, budget)
    packet = decode(certificate.document, budget.limits)
    require(packet["stability"]["model"] == _DOMINANCE, "REQUESTED_SOLVER_METHOD")
    checked = certificate.outcome()
    claim = certificate.claim()
    coordinate_enclosures, quantity_enclosure = _requested_enclosures(certificate, budget)

    return {
        "format": PROOF_INPUT,
        "selection_sha256": adopted_digest,
        "packet_sha256": selection["packet_sha256"],
        "request_sha256": selection["request_sha256"],
        "claim_sha256": certificate.claim_sha256,
        "original_problem": claim,
        "residual": {**packet["residual"], "squared": checked["residual_squared"]},
        "stability": packet["stability"],
        "derived_coordinate_radius": checked["algebraic_radius"],
        "requested_coordinate_enclosures": coordinate_enclosures,
        "requested_affine_quantity_enclosure": quantity_enclosure,
        "unresolved_channels": checked["unresolved_channels"],
        "formal_intake": "GEOLEAN-IN-W41-A01",
        "required_theorem": "GeoLean.General.SolverCertificate.encloses_requested_original_solution",
        "formal_intake_complete": False,
        "physical_error_established": False,
    }
