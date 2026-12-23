"""Prepare exact exchange geometry, local errors and an independently selected QoI."""

from fractions import Fraction

from ..core.budget import Budget
from ..core.codec import canonical, decode, raw_digest
from ..core.errors import require
from ..core.measures import q
from ..numerics.multiscale_transfer import verify_multiscale_transfer
from ..numerics.rational import format_q
from .geolean_handoff_common import fields


REQUEST = "scicert-component-exchange-qoi-request/1"
REFERENCE = "scicert-component-exchange-reference/1"
PROOF_INPUT = "scicert-component-exchange-proof-input/1"


def prepare_component_exchange(source_raw, request_raw, reference_raw, *, budget=None):
    """Recompute nonmatching-interface fluxes and compare the same geometric support."""
    budget = budget or Budget()
    limits = budget.limits
    originals = (source_raw, request_raw, reference_raw)
    require(all(type(raw) is bytes for raw in originals), "EXCHANGE_QOI_ORIGINALS")
    require(all(len(raw) <= limits.bytes for raw in originals), "BYTE_LIMIT")
    roots = {"source_sha256": raw_digest(source_raw), "reference_sha256": raw_digest(reference_raw)}
    request = fields(decode(request_raw, limits), (
        "format", *roots, "quantity", "side", "weights", "maximum_local_error", "maximum_qoi_error",
    ), "EXCHANGE_QOI_REQUEST")
    require(request["format"] == REQUEST and all(request[key] == pin for key, pin in roots.items()),
            "EXCHANGE_QOI_BINDING")
    quantity, side = request["quantity"], request["side"]
    require(quantity in ("mass", "energy") and side in ("left", "right"), "EXCHANGE_QOI_QUANTITY")
    maximum_local = q(request["maximum_local_error"], budget)
    maximum_qoi = q(request["maximum_qoi_error"], budget)
    require(maximum_local >= 0 and maximum_qoi >= 0, "EXCHANGE_QOI_TOLERANCE")

    reference = fields(decode(reference_raw, limits), ("format", "quantity", "side", "overlaps"),
                       "EXCHANGE_QOI_REFERENCE")
    require((reference["format"], reference["quantity"], reference["side"]) == (REFERENCE, quantity, side),
            "EXCHANGE_QOI_REFERENCE_SCOPE")
    result = verify_multiscale_transfer(decode(source_raw, limits), budget=budget)
    overlaps, refs, weights = result["exchanges"], reference["overlaps"], request["weights"]
    require(type(refs) is list and type(weights) is list and len(refs) == len(weights) == len(overlaps),
            "EXCHANGE_QOI_ROSTER")

    computed = independent = Fraction()
    rows = []
    for overlap, ref, weight in zip(overlaps, refs, weights, strict=True):
        pair = {key: overlap[key] for key in ("left_facet", "right_facet")}
        support = {**pair, "overlap_vertices": overlap["overlap_vertices"]}
        ref = fields(ref, (*support, "outward_flux"), "EXCHANGE_QOI_REFERENCE_ROW")
        weight = fields(weight, (*pair, "weight"), "EXCHANGE_QOI_WEIGHT")
        require(canonical({key: ref[key] for key in support}, limits) == canonical(support, limits) and
                canonical({key: weight[key] for key in pair}, limits) == canonical(pair, limits),
                "EXCHANGE_QOI_SUPPORT")
        flux = q(overlap[quantity][side + "_outward_flux"], budget)
        expected = q(ref["outward_flux"], budget)
        error = budget.fraction(abs(flux - expected))
        require(error <= maximum_local, "EXCHANGE_QOI_LOCAL_TOLERANCE")
        coefficient = q(weight["weight"], budget)
        computed = budget.fraction(computed + budget.fraction(coefficient * flux))
        independent = budget.fraction(independent + budget.fraction(coefficient * expected))
        rows.append({
            **support,
            "overlap_measure_squared": overlap["overlap_measure_squared"],
            "weight": format_q(coefficient),
            "computed_outward_flux": format_q(flux),
            "reference_outward_flux": format_q(expected),
            "absolute_local_error": format_q(error),
        })

    discrepancy = budget.fraction(abs(computed - independent))
    require(discrepancy <= maximum_qoi, "EXCHANGE_QOI_OUTPUT_TOLERANCE")
    return {
        "format": PROOF_INPUT,
        **roots,
        "request_sha256": raw_digest(request_raw),
        "quantity": quantity,
        "side": side,
        "overlaps": rows,
        "component_budgets": result["components"],
        "weighted_output": {
            "computed": format_q(computed), "reference": format_q(independent),
            "absolute_error": format_q(discrepancy),
        },
        "intake_task": "GEOLEAN-IN-W42-SCI01",
        "formal_intake_complete": False,
        "physical_reference_correspondence_established": False,
    }
