"""Prepare exact pressure and signed volume remaps on the DuMuX interface."""

from fractions import Fraction

from ..core.budget import Budget
from .conservative_remap import assess_overlap
from .faulted_mortar_capture import rational


def _cells(component, *, signed_volume=False):
    return [
        {
            "native_facet": [face["element"], face["local_facet"]],
            "interval": face["interval"],
            **({"outward_flux": face["flux"]} if signed_volume else
               {"mean": component["native_cells"][face["element"]]["vtk_pressure"]}),
        }
        for face in component["interface_faces"]
    ]


def _measure(cells):
    return {index: Fraction(upper) - Fraction(lower)
            for index, (lower, upper) in enumerate(row["interval"] for row in cells)}


def _antiderivative(donor, endpoint):
    integral = Fraction()
    for row in donor:
        lower, upper = map(Fraction, row["interval"])
        integral += max(Fraction(), min(upper, endpoint) - lower) * Fraction(row["mean"])
    return integral


def _overlap_widths(projection, donor, receiver):
    donor_by_facet, receiver_by_facet = (
        {tuple(row["native_facet"]): index for index, row in enumerate(cells)}
        for cells in (donor, receiver)
    )
    overlaps = {}
    for row in projection["registered_interface_overlaps"]:
        source, target = map(tuple, row["native_facets"])
        key = donor_by_facet[source], receiver_by_facet[target]
        lower, upper = map(Fraction, row["registered_interval"])
        overlaps[key] = overlaps.get(key, Fraction()) + upper - lower
    return overlaps


def pressure_remap(projection):
    """Compare the exact remap with an independent integration of the printed step field."""
    components = projection["components"]
    donor = _cells(components["domain_2"])
    receiver = _cells(components["fault_0"])
    source_widths, target_widths = _measure(donor), _measure(receiver)
    overlaps = _overlap_widths(projection, donor, receiver)
    analytic = {}
    for index, row in enumerate(receiver):
        lower, upper = map(Fraction, row["interval"])
        analytic[index] = (_antiderivative(donor, upper) - _antiderivative(donor, lower)) / (upper - lower)
    checked = assess_overlap(
        source_widths, target_widths, overlaps, {}, {},
        {index: (Fraction(row["mean"]), Fraction()) for index, row in enumerate(donor)},
        analytic, intensive=True, duration=Fraction(1), target=0, tolerance=Fraction(), budget=Budget(),
    )
    mapped = checked["destination"]
    if checked["candidate_inventory_imbalance"] != "0/1" or any(
        mapped[index]["absolute_error_upper"] != "0/1" for index in analytic
    ):
        raise ValueError("Overlap remap disagrees with the independent step-field integral")

    receivers = []
    for index, row in enumerate(receiver):
        mean = mapped[index]["mapped_value"]
        observed = row["mean"]
        receivers.append({
            **row,
            "mean": mean,
            "analytic_mean": rational(analytic[index]),
            "observed_fault_cell_pressure": observed,
            "absolute_observed_difference": rational(abs(Fraction(mean) - Fraction(observed))),
        })
    return {
        "format": "scicert-w42-faulted-pressure-remap/1",
        "capture_sha256": projection["capture_sha256"],
        "mesh_sha256": {name: component["vtk_sha256"] for name, component in components.items()},
        "coordinate_tolerance": projection["coordinate_tolerance"],
        "scope": "Piecewise-constant trace of the printed cell pressures on the registered printed intervals.",
        "donors": donor,
        "receivers": receivers,
        "conserved_field_integral": checked["mapped_time_mean_inventory"],
        "maximum_observed_fault_pressure_difference": rational(max(
            Fraction(row["absolute_observed_difference"]) for row in receivers
        )),
        "receiver_delivery_observed": False,
        "physical_qualification_established": False,
    }


def signed_volume_remap(projection):
    """Transfer the captured outward facet moments as signed extensive quantities."""
    components = projection["components"]
    donors = _cells(components["domain_2"], signed_volume=True)
    receivers = _cells(components["fault_0"], signed_volume=True)
    donor_widths, receiver_widths = _measure(donors), _measure(receivers)
    source_flux = {index: Fraction(cell["outward_flux"]) for index, cell in enumerate(donors)}
    densities = [{"interval": cell["interval"], "mean": source_flux[index] / donor_widths[index]}
                 for index, cell in enumerate(donors)]
    reference = {}
    for index, cell in enumerate(receivers):
        lower, upper = map(Fraction, cell["interval"])
        reference[index] = _antiderivative(densities, upper) - _antiderivative(densities, lower)
    active_source = dict.fromkeys(donor_widths, Fraction(1))
    active_receiver = dict.fromkeys(receiver_widths, Fraction(1))
    checked = assess_overlap(
        donor_widths, receiver_widths, _overlap_widths(projection, donors, receivers), active_source, active_receiver,
        {index: (value, Fraction()) for index, value in source_flux.items()}, reference,
        intensive=False, duration=Fraction(1), target=0, tolerance=Fraction(), budget=Budget(),
    )
    mapped = checked["destination"]
    if checked["candidate_inventory_imbalance"] != "0/1" or any(
        row["absolute_error_upper"] != "0/1" for row in mapped.values()
    ):
        raise ValueError("Normal volume remap disagrees with the independent facet integral")
    received, differences = [], []
    for index, cell in enumerate(receivers):
        expected = -Fraction(mapped[index]["mapped_value"])
        observed = Fraction(cell["outward_flux"])
        residual = observed - expected
        differences.append(residual)
        received.append({
            "native_facet": cell["native_facet"], "interval": cell["interval"],
            "projected_receiver_outward_flux": rational(expected),
            "reference_receiver_outward_flux": rational(-reference[index]),
            "observed_receiver_outward_flux": rational(observed), "signed_mismatch": rational(residual),
        })
    mismatch = sum(differences, Fraction())
    if mismatch != Fraction(projection["signed_total_mismatch"]):
        raise ValueError("Remapped and recorded signed interface totals differ")
    return {
        "format": "scicert-w42-faulted-signed-volume-remap/1",
        "capture_sha256": projection["capture_sha256"],
        "mesh_sha256": {name: component["vtk_sha256"] for name, component in components.items()},
        "coordinate_tolerance": projection["coordinate_tolerance"],
        "scope": "Signed normal volume moments split with exact piecewise-constant trace density on the printed support.",
        "donors": donors, "receivers": received,
        "donor_outward_total": checked["mapped_time_mean_inventory"],
        "projected_receiver_outward_total": rational(-sum(reference.values(), Fraction())),
        "observed_signed_exchange_residual": rational(mismatch),
        "maximum_absolute_local_signed_mismatch": rational(max(map(abs, differences))),
        "receiver_delivery_observed": False,
        "physical_qualification_established": False,
    }
