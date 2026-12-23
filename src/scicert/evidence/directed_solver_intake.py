"""Prepare exact original-source finite IEEE residual evidence."""

from ..core.budget import Budget
from ..core.errors import require
from ..numerics.ieee import decode_ieee
from ..numerics.rational import format_q
from ..numerics.solver_certificates import IEEE_MAGNITUDE_WITNESS, IEEE_UPPER_WITNESS
from .solver_intake import _selected_certificate


PROOF_INPUT = "scicert-directed-solver-proof-input/1"
_GEOLEAN = "GeoLean.General.SolverReplay.Consequences.ieee_outward_residual_upper"


def prepare_directed_solver_intake(selection_raw, packet_raw, request_raw, *, adopted_digest, budget=None):
    """Carry the original ordered IEEE witnesses to the selected proof scope."""
    budget = budget or Budget()
    selection, certificate = _selected_certificate(selection_raw, packet_raw, request_raw, adopted_digest, budget)
    result = certificate.outcome()
    arithmetic = result.get("arithmetic")
    require(arithmetic is not None, "DIRECTED_SOLVER_ARITHMETIC")
    profile = arithmetic["outward_rounding"]
    outward = arithmetic["residual_upper_enclosure"]
    lower = decode_ieee(int(outward["lower"], 16), format=outward["format"]).value
    upper = decode_ieee(int(outward["upper"], 16), format=outward["format"]).value
    finite_reference = {
        "format": outward["format"],
        "lower": {"bits": outward["lower"], "rational": format_q(lower)},
        "upper": {"bits": outward["upper"], "rational": format_q(upper)},
        "upper_squared": format_q(budget.fraction(upper**2)),
    }
    extended = profile == IEEE_MAGNITUDE_WITNESS
    return {
        "format": PROOF_INPUT,
        "selection_sha256": adopted_digest,
        "packet_sha256": selection["packet_sha256"],
        "request_sha256": selection["request_sha256"],
        "claim_sha256": certificate.claim_sha256,
        "profile": profile,
        "residual_upper_enclosure": finite_reference,
        "residual_squared": result["residual_squared"],
        "derived_coordinate_radius": result["algebraic_radius"],
        "ordered_residual_magnitudes": arithmetic["residual_magnitude_enclosures"] if extended else [],
        "sum_of_squared_magnitude_uppers": arithmetic["residual_magnitude_squared_upper"] if extended else None,
        "formal_intake": "GEOLEAN-IN-W41-A02",
        "required_theorem": _GEOLEAN if profile == IEEE_UPPER_WITNESS else None,
        "extended_formal_correspondence_pending": extended,
        "formal_intake_complete": False,
        "producer_roundoff_established": False,
    }
