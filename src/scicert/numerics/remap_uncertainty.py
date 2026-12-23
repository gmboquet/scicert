"""Project a common remap into a linear functional of its receiving cells."""
from fractions import Fraction

from scicert.core.errors import require
from .closed_intervals import union
from .rational import format_q, rational
from .remap_surrogate import enclose


_ERROR_KINDS = {"numerical", "coupling", "observation", "structural", "surrogate", "inference"}
_CODE = "SPACETIME_TRANSFER_FUNCTIONAL"


def _weights(value, cells, budget):
    require(type(value) is dict and 0 < len(value) <= len(cells) and value.keys() <= cells.keys(), _CODE)
    budget.tick(len(value))
    return {key: rational(encoded, budget.limits.input_integer_bits) for key, encoded in value.items()}


def _source_error_channels(rows, sensitivities, budget):
    require(type(rows) is dict, _CODE + "_ERRORS")
    result = {}
    for name, row in rows.items():
        budget.tick()
        require(name and type(row) is dict and row.keys() == {"kind", "amplitudes"}
                and type(row["kind"]) is str and row["kind"] in _ERROR_KINDS, _CODE + "_ERRORS")
        amplitudes = _weights(row["amplitudes"], sensitivities, budget)
        response = Fraction(0)
        for donor, change in amplitudes.items():
            response = budget.fraction(response + budget.fraction(sensitivities[donor] * change))
        result[name] = {"kind": row["kind"], "signed_response": response}
    return result


def _zero_integral_support(pieces, volume, budget):
    """Support of a unit-bounded subcell deviation whose donor integral is zero."""
    # Subtracting a constant coefficient leaves the integral unchanged.
    # A volume-weighted median minimizes the integral of the absolute residual.
    # Deviations of opposite signs on either side of the median attain the bound,
    # with any required zero-integral adjustment on pieces at the median.
    budget.tick(len(pieces))
    accumulated = Fraction(0)
    median = None
    for coefficient, weight in sorted(pieces):
        accumulated = budget.fraction(accumulated + weight)
        if 2 * accumulated >= volume:
            median = coefficient
            break
    require(median is not None, _CODE + "_DONOR_SUPPORT")
    support = Fraction(0)
    for coefficient, weight in pieces:
        support = budget.fraction(support + budget.fraction(weight * abs(coefficient - median)))
    return support


def _projection(values, sensitivities, subcell_support, mean_radius, budget, surrogate):
    mapped = subcell_radius = Fraction(0)
    for name, (value, deviation) in values.items():
        mapped = budget.fraction(mapped + budget.fraction(sensitivities[name] * value))
        subcell_radius = budget.fraction(subcell_radius + budget.fraction(subcell_support[name] * deviation))
    radius = budget.fraction(mean_radius + subcell_radius)
    support = (mapped, mapped)
    report = None
    if surrogate is not None:
        support, report = enclose(surrogate, sensitivities, budget)
    bounds = budget.fraction(support[0] - radius), budget.fraction(support[1] + radius)
    return bounds, mapped, subcell_radius, report


def _absolute_error(bounds, candidate, budget):
    lower, upper = bounds
    distance = max(Fraction(0), budget.fraction(lower - candidate), budget.fraction(candidate - upper))
    radius = max(abs(budget.fraction(lower - candidate)), abs(budget.fraction(upper - candidate)))
    return distance, radius


def _decision(minimum, maximum, tolerance):
    if maximum <= tolerance:
        return "WITHIN_TOLERANCE"
    if minimum > tolerance:
        return "OUTSIDE_TOLERANCE"
    return "OPEN"


def project(spec, donor_volumes, receiver_volumes, overlaps, donor_durations, receiver_durations,
            inputs, candidate, *, alternatives, intensive, budget, surrogate=None, allow_zero=False):
    require(type(spec) is dict and spec.keys() == {"coefficients", "maximum_absolute_error", "source_mean_errors"},
            _CODE)
    weights = _weights(spec["coefficients"], receiver_volumes, budget)
    require(allow_zero or any(weights.values()), _CODE + "_COEFFICIENTS")
    tolerance = rational(spec["maximum_absolute_error"], budget.limits.input_integer_bits)
    require(tolerance >= 0, _CODE + "_TOLERANCE")

    donor_measure = donor_volumes if intensive else donor_durations
    receiver_measure = receiver_volumes if intensive else receiver_durations
    coefficients = {cell: budget.fraction(weights.get(cell, Fraction(0)) / measure)
                    for cell, measure in receiver_measure.items()}
    pieces = {donor: [] for donor in donor_volumes}
    for (donor, receiver), volume in overlaps.items():
        budget.tick()
        pieces[donor].append((coefficients[receiver], volume))

    sensitivities = {}
    subcell_support = {}
    for donor, volume in donor_volumes.items():
        weighted = Fraction(0)
        for coefficient, measure in pieces[donor]:
            weighted = budget.fraction(weighted + budget.fraction(coefficient * measure))
        sensitivities[donor] = budget.fraction(weighted * donor_measure[donor] / volume)
        subcell_support[donor] = _zero_integral_support(pieces[donor], volume, budget)

    candidate_value = Fraction(0)
    for cell, coefficient in weights.items():
        candidate_value = budget.fraction(candidate_value + budget.fraction(coefficient * candidate[cell]))
    channels = _source_error_channels(spec["source_mean_errors"], sensitivities, budget)
    mean_radius = Fraction(0)
    for row in channels.values():
        mean_radius = budget.fraction(mean_radius + abs(row["signed_response"]))
        row["signed_response"] = format_q(row["signed_response"])
    bounds, mapped, subcell_radius, surrogate_result = _projection(
        inputs, sensitivities, subcell_support, mean_radius, budget, surrogate
    )
    minimum, maximum = _absolute_error(bounds, candidate_value, budget)
    result = {
        "format": "scicert-spacetime-transfer-functional-result/1",
        "conditional_status": _decision(minimum, maximum, tolerance),
        "coefficients": spec["coefficients"],
        "maximum_absolute_error": format_q(tolerance),
        "candidate_value": format_q(candidate_value),
        "mapped_value": format_q(mapped),
        "mapped_enclosure": list(map(format_q, bounds)),
        "absolute_error_enclosure": [format_q(minimum), format_q(maximum)],
        "zero_integral_subcell_radius": format_q(subcell_radius),
        "source_mean_error_radius": format_q(mean_radius),
        "source_mean_error_responses": channels,
        "source_mean_error_model": "shared-signed-unit-box-per-channel/v1",
        "empirical_error_calibration_established": False,
    }
    if surrogate_result is not None:
        result["surrogate_witness"] = surrogate_result
    if alternatives:
        support = [bounds]
        by_alternative = {}
        for name, (pin, field, pair) in alternatives.items():
            candidate_band, center, subcell, witness = _projection(
                field, sensitivities, subcell_support, mean_radius, budget, pair
            )
            support.append(candidate_band)
            low, high = _absolute_error(candidate_band, candidate_value, budget)
            by_alternative[name] = {
                "source_field_sha256": pin,
                "mapped_value": format_q(center),
                "mapped_enclosure": list(map(format_q, candidate_band)),
                "zero_integral_subcell_radius": format_q(subcell),
                "absolute_error_enclosure": [format_q(low), format_q(high)],
                "conditional_status": _decision(low, high, tolerance),
            }
            if witness is not None:
                by_alternative[name]["surrogate_witness"] = witness
            minimum, maximum = min(minimum, low), max(maximum, high)
        result["structural_alternatives"] = {
            "by_alternative": by_alternative,
            "mapped_interval_union": [list(map(format_q, band)) for band in union(support)],
            "absolute_error_enclosure": [format_q(minimum), format_q(maximum)],
            "conditional_status": _decision(minimum, maximum, tolerance),
        }
    return result
