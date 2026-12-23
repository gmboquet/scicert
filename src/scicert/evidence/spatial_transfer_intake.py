"""Bind conservative scalar remap and checked flux on the same original interface."""

from fractions import Fraction

from ..core.budget import Budget
from ..core.codec import decode, raw_digest
from ..core.errors import require
from ..core.measures import q
from ..core.types import unit_type
from ..numerics.conservative_remap import assess_overlap
from ..numerics.rational import format_q
from .component_exchange_intake import prepare_component_exchange
from .geolean_handoff_common import fields, original_reader


REQUEST = "scicert-spatial-exchange-proof-request/1"
FIELD = "scicert-spatial-exchange-field/1"
REFERENCE = "scicert-spatial-exchange-receiver-reference/1"
PROOF_INPUT = "scicert-spatial-exchange-proof-input/1"
ORIGINAL_ROLES = ("exchange_sha256", "boundary_request_sha256", "boundary_reference_sha256",
                  "field_sha256", "receiver_reference_sha256")


def _intervals(facets, axis, budget):
    code = "SPATIAL_EXCHANGE_INTERVAL_GRID"
    intervals, transverse = [], set()
    for index, facet in enumerate(facets):
        first, second = facet["vertices"]
        transverse.update(q(point[1 - axis], budget) for point in (first, second))
        lower, upper = sorted(q(point[axis], budget) for point in (first, second))
        require(lower < upper, code)
        intervals.append((lower, upper, index))
    require(len(transverse) == 1, code)
    intervals.sort()
    require(all(left[1] == right[0] for left, right in zip(intervals, intervals[1:])), code)
    return intervals, next(iter(transverse))


def _values(raw, count, budget, code):
    require(type(raw) is list and len(raw) == count, code)
    return [q(entry, budget) for entry in raw]


def prepare_spatial_exchange(request_raw, original, *, budget=None):
    """Prepare exact interval conservation and finite boundary evidence on one axis."""
    budget = budget or Budget()
    limits = budget.limits
    require(callable(original), "SPATIAL_EXCHANGE_ORIGINALS")
    read = original_reader(original, (), prefix="SPATIAL_EXCHANGE")
    request = fields(decode(request_raw, limits), (
        "format", *ORIGINAL_ROLES, "axis", "weights", "maximum_local_error", "maximum_quantity_error",
    ), "SPATIAL_EXCHANGE_REQUEST")
    require(request["format"] == REQUEST, "SPATIAL_EXCHANGE_REQUEST")
    axis = request["axis"]
    require(type(axis) is int and axis in (0, 1), "SPATIAL_EXCHANGE_AXIS")
    local_cap = q(request["maximum_local_error"], budget)
    quantity_cap = q(request["maximum_quantity_error"], budget)
    require(local_cap >= 0 and quantity_cap >= 0, "SPATIAL_EXCHANGE_TOLERANCE")

    source, boundary_request, boundary_reference, field_raw, receiver_reference = (
        read(request[key], limits.bytes) for key in ORIGINAL_ROLES
    )
    boundary = prepare_component_exchange(source, boundary_request, boundary_reference, budget=budget)
    components = decode(source, limits)["components"]
    donors, donor_line = _intervals(components[0]["facets"], axis, budget)
    receivers, receiver_line = _intervals(components[1]["facets"], axis, budget)
    require(donor_line == receiver_line and donors[0][0] == receivers[0][0]
            and donors[-1][1] == receivers[-1][1], "SPATIAL_EXCHANGE_COMMON_DOMAIN")

    field = fields(decode(field_raw, limits), ("format", "exchange_sha256", "quantity", "unit",
                                              "donor_means", "receiver_means"), "SPATIAL_EXCHANGE_FIELD")
    reference = fields(decode(receiver_reference, limits), ("format", "exchange_sha256", "quantity", "unit",
                                                          "receiver_means"), "SPATIAL_EXCHANGE_REFERENCE")
    identity = request["exchange_sha256"]
    quantity, unit = field["quantity"], field["unit"]
    unit_type(unit)
    require(field["format"] == FIELD and reference["format"] == REFERENCE
            and type(quantity) is str and bool(quantity)
            and field["exchange_sha256"] == reference["exchange_sha256"] == identity
            and reference["quantity"] == quantity and unit_type(reference["unit"]) == unit_type(unit),
            "SPATIAL_EXCHANGE_FIELD_BINDING")
    inputs = _values(field["donor_means"], len(donors), budget, "SPATIAL_EXCHANGE_DONOR_VALUES")
    delivered = _values(field["receiver_means"], len(receivers), budget, "SPATIAL_EXCHANGE_RECEIVER_VALUES")
    expected = _values(reference["receiver_means"], len(receivers), budget, "SPATIAL_EXCHANGE_REFERENCE_VALUES")
    weights = _values(request["weights"], len(receivers), budget, "SPATIAL_EXCHANGE_WEIGHTS")
    require(all(value >= 0 for value in (*inputs, *delivered, *expected)), "SPATIAL_EXCHANGE_POSITIVITY")

    widths = [{index: budget.fraction(upper - lower) for lower, upper, index in grid}
              for grid in (donors, receivers)]
    overlaps = {}
    for overlap in boundary["overlaps"]:
        first, second = overlap["overlap_vertices"]
        overlaps[overlap["left_facet"], overlap["right_facet"]] = budget.fraction(
            abs(q(second[axis], budget) - q(first[axis], budget))
        )
    zero = Fraction()
    remap = assess_overlap(
        *widths, overlaps, {}, {}, {index: (value, zero) for index, value in enumerate(inputs)},
        dict(enumerate(delivered)), intensive=True, duration=Fraction(1), target=0, tolerance=zero, budget=budget,
    )
    require(remap["candidate_inventory_imbalance"] == "0/1", "SPATIAL_EXCHANGE_CONSERVATION")
    require(all(row["absolute_error_upper"] == "0/1" for row in remap["destination"].values()),
            "SPATIAL_EXCHANGE_RECONSTRUCTION")

    quantity_value = quantity_reference = Fraction()
    receiver_rows = []
    for lower, upper, index in receivers:
        error = budget.fraction(abs(delivered[index] - expected[index]))
        require(error <= local_cap, "SPATIAL_EXCHANGE_LOCAL_ACCURACY")
        width = widths[1][index]
        factor = budget.fraction(width * weights[index])
        quantity_value = budget.fraction(quantity_value + factor * delivered[index])
        quantity_reference = budget.fraction(quantity_reference + factor * expected[index])
        receiver_rows.append({
            "facet": index,
            "interval": [format_q(lower), format_q(upper)],
            "mean": format_q(delivered[index]),
            "integral": format_q(budget.fraction(width * delivered[index])),
            "absolute_local_error": format_q(error),
        })
    discrepancy = budget.fraction(abs(quantity_value - quantity_reference))
    require(discrepancy <= quantity_cap, "SPATIAL_EXCHANGE_QUANTITY_ACCURACY")
    return {
        "format": PROOF_INPUT,
        "request_sha256": raw_digest(request_raw),
        **{key: request[key] for key in ORIGINAL_ROLES},
        "axis": axis,
        "constant_transverse_coordinate": format_q(donor_line),
        "quantity": quantity, "mean_unit": unit,
        "donors": [{"facet": index, "interval": [format_q(lower), format_q(upper)], "mean": format_q(inputs[index])}
                   for lower, upper, index in donors],
        "receivers": receiver_rows,
        "overlap_widths": [{"donor": left, "receiver": right, "width": format_q(width)}
                           for (left, right), width in sorted(overlaps.items())],
        "conserved_field_integral": remap["mapped_time_mean_inventory"],
        "weighted_field_integral": {
            "value": format_q(quantity_value), "reference": format_q(quantity_reference),
            "absolute_error": format_q(discrepancy),
        },
        "boundary": boundary,
        "formal_intake": "GEOLEAN-IN-W42-SCI01",
        "formal_intake_complete": False,
        "physical_qualification_established": False,
    }
