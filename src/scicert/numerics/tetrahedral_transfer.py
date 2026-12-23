"""Exact finite-volume transfer of a nonnegative inventory at one physical epoch.

Each donor supplies its mean density (or total amount), Cartesian density
gradient and a bound on the absolute deviation from that affine field. The
deviation has mean zero over the whole donor. These are adopted reconstruction
assumptions. Static straight-sided tetrahedra and all values use coherent SI.
The /2 weighted target applies dimensionless coefficients to receiver cell
inventories. The top-level tolerance is in inventory units. The target's
cell tolerance is in the input reading unit and applies to every receiver.
One residual field per donor is shared across all receivers and may be any
measurable bounded zero-mean function. Donor residuals can vary independently.
The weighted value interval is attainable under these assumptions.
"""
from collections.abc import Mapping
from dataclasses import dataclass
from fractions import Fraction

from scicert.core.budget import Budget
from scicert.core.codec import canonical, decode, raw_digest
from scicert.core.errors import require
from scicert.core.types import unit_type
from scicert.evidence.vector_observations import _digest, _fields, _label
from . import spacetime_mesh as mesh
from .rational import rational
from .swept_receiver import _wire
from .tetrahedral_overlap import overlay_moments

REQUEST = "scicert-tetrahedral-transfer-request/1"
WEIGHTED_REQUEST = "scicert-tetrahedral-transfer-request/2"
DOMAIN = "scicert-cartesian-tetrahedral-domain/1"
GRID = "scicert-cartesian-tetrahedral-mesh/1"
FIELD = "scicert-tetrahedral-donor-field/1"
CANDIDATE = "scicert-tetrahedral-receiver-candidate/1"
RESULT = "scicert-tetrahedral-transfer-result/1"
WEIGHTED_RESULT = "scicert-tetrahedral-transfer-result/2"
WEIGHTED_SUM = "inventory-weighted-sum/v1"
INTENSIVE = "cell-volume-mean-density"
EXTENSIVE = "cell-total-inventory"
RECONSTRUCTION = "cell-affine-density-with-bounded-zero-mean-residual"
VALUE_SCALE = "coherent-si-additive-ratio-scale"
COORDINATES = ("axes", "frame", "epoch", "coordinate_system", "space_unit")
READING = ("quantity", "representation", "unit", "frame", "epoch")
FILES = ("domain", "source_grid", "destination_grid", "field", "candidate")
SOURCE_PINS = dict(zip(FILES, ("domain_digest", "source_grid_digest", "destination_grid_digest",
                              "source_field_digest", "candidate_digest"), strict=True))
SOURCE_PINS.update(frame="frame_digest", epoch="epoch_digest")
TARGET_FIELDS = ("quantity", "representation", "unit", "target", "maximum_absolute_error")
ZERO = Fraction(0)


@dataclass
class Partition:
    elements: list
    volumes: dict
    centers: dict


def _vector(row, budget):
    require(type(row) is list and len(row) == 3, "TETRAHEDRAL_VECTOR")
    return tuple(rational(v, budget.limits.input_integer_bits) for v in row)


def _partition(doc, domain, budget):
    role = "elements" if domain else "cells"
    _fields(doc, ("format", *COORDINATES, "vertices", role), "TETRAHEDRAL_MESH")
    require(doc["format"] == (DOMAIN if domain else GRID) and doc["space_unit"] == "m"
            and doc["coordinate_system"] == "orthonormal-cartesian", "TETRAHEDRAL_COORDINATES")
    axes = doc["axes"]
    require(type(axes) is list and len(axes) == 3, "TETRAHEDRAL_COORDINATES")
    for axis in axes:
        _label(axis)
    require(len(set(axes)) == 3, "TETRAHEDRAL_COORDINATES")
    require(type(doc["vertices"]) is list and len(doc["vertices"]) >= 4, "TETRAHEDRAL_VERTICES")
    vertices = [_vector(row, budget) for row in doc["vertices"]]
    cells = [{"cell": "domain", "elements": doc[role]}] if domain else doc[role]
    require(type(cells) is list and cells, "TETRAHEDRAL_CELL_INVENTORY")
    used, elements, volumes, centers = set(), [], {}, {}
    for cell in cells:
        _fields(cell, ("cell", "elements"), "TETRAHEDRAL_CELL")
        name = cell["cell"]
        _label(name)
        require(name not in volumes and type(cell["elements"]) is list and cell["elements"],
                "TETRAHEDRAL_CELL_INVENTORY")
        volume = ZERO
        moments = [ZERO] * 3
        for ids in cell["elements"]:
            require(type(ids) is list and len(ids) == 4 and all(type(i) is int and 0 <= i < len(vertices) for i in ids),
                    "TETRAHEDRAL_VERTEX_INDEX")
            used.update(ids)
            element = mesh.Element.from_vertices(name, [vertices[i] for i in ids], budget)
            elements.append(element)
            volume = budget.fraction(volume + element.volume)
            for axis, coords in enumerate(zip(*element.vertices, strict=True)):
                moments[axis] = budget.fraction(moments[axis] + element.volume * sum(coords) / 4)
        volumes[name] = volume
        centers[name] = tuple(budget.fraction(moment / volume) for moment in moments)
    require(len(used) == len(vertices), "TETRAHEDRAL_UNUSED_VERTEX")
    mesh.disjoint(elements, budget)
    return Partition(elements, volumes, centers)


@dataclass(frozen=True)
class Reconstruction:
    mean: Fraction
    gradient: tuple
    deviation: Fraction


@dataclass(frozen=True)
class InventoryTarget:
    weights: dict[str, Fraction]
    cell_tolerance: Fraction


def parse_weighted_target(target, input_integer_bits=4096):
    _fields(target, ("kind", "weights", "maximum_cell_absolute_error"), "TETRAHEDRAL_TARGET")
    require(target["kind"] == WEIGHTED_SUM and type(target["weights"]) is list and target["weights"],
            "TETRAHEDRAL_TARGET")
    weights = {}
    for row in target["weights"]:
        _fields(row, ("cell", "weight"), "TETRAHEDRAL_TARGET_WEIGHT")
        cell = row["cell"]
        _label(cell)
        require(cell not in weights, "TETRAHEDRAL_TARGET_WEIGHT")
        weights[cell] = rational(row["weight"], input_integer_bits)
    cell_tolerance = rational(target["maximum_cell_absolute_error"], input_integer_bits)
    require(cell_tolerance >= 0, "TETRAHEDRAL_TOLERANCE")
    return InventoryTarget(weights, cell_tolerance)


def _values(rows, partition, *, donor, intensive, budget):
    require(type(rows) is list and len(rows) == len(partition.volumes), "TETRAHEDRAL_FIELD_INVENTORY")
    values = {}
    for row in rows:
        keys = ("cell", "value", "density_gradient", "density_deviation") if donor else ("cell", "value")
        _fields(row, keys, "TETRAHEDRAL_FIELD_ROW")
        cell = row["cell"]
        require(type(cell) is str and cell in partition.volumes and cell not in values, "TETRAHEDRAL_FIELD_INVENTORY")
        value = rational(row["value"], budget.limits.input_integer_bits)
        require(value >= 0, "TETRAHEDRAL_NEGATIVE_VALUE")
        if donor:
            gradient = _vector(row["density_gradient"], budget)
            delta = rational(row["density_deviation"], budget.limits.input_integer_bits)
            require(delta >= 0, "TETRAHEDRAL_DENSITY_DEVIATION")
            mean = value if intensive else budget.fraction(value / partition.volumes[cell])
            values[cell] = Reconstruction(mean, gradient, delta)
        else:
            values[cell] = value
    if donor:
        # An affine function reaches its minimum on a tetrahedron at a vertex.
        for element in partition.elements:
            field = values[element.cell]
            for point in element.vertices:
                offset = mesh._sub(point, partition.centers[element.cell])
                density = budget.fraction(field.mean + mesh._dot(field.gradient, offset))
                require(density >= field.deviation, "TETRAHEDRAL_DENSITY_ENVELOPE_NEGATIVE")
    return values


def _local_accuracy(errors, tolerance):
    """Classify every receiver before any aggregate inventory cancellation."""
    cells = {}
    counts = {"within_tolerance": 0, "outside_tolerance": 0, "inconclusive": 0}
    for cell, (lower, upper) in sorted(errors.items()):
        if upper <= tolerance:
            status = "WITHIN_TOLERANCE"
            counts["within_tolerance"] += 1
        elif lower > tolerance:
            status = "OUTSIDE_TOLERANCE"
            counts["outside_tolerance"] += 1
        else:
            status = "INCONCLUSIVE_SUBCELL_VARIATION"
            counts["inconclusive"] += 1
        cells[cell] = {"status": status, "absolute_error_interval": [_wire(lower), _wire(upper)]}
    if counts["outside_tolerance"]:
        status = "LOCAL_ERROR_OUTSIDE_TOLERANCE"
    elif counts["inconclusive"]:
        status = "INCONCLUSIVE_SUBCELL_VARIATION"
    else:
        status = "ALL_CELLS_WITHIN_TOLERANCE"
    return {"status": status, "tolerance": _wire(tolerance), "cells": cells,
            "cell_counts": counts, "scope": "every-receiver-cell-before-inventory-aggregation"}


def _donor_weighted_radius(volumes, volume, deviation, budget):
    """Return the support radius and the residual on median-weight overlaps.

    Subtracting a constant weight leaves the integral against the zero-mean
    residual unchanged. A volume-weighted median minimizes the resulting L1
    bound. To attain it, take +deviation above the median and -deviation
    below it. The balancing residual on median regions fits within the
    deviation because each side occupies at most half of the donor.
    """
    below = ZERO
    for median, at_median in sorted(volumes.items()):
        through_median = budget.fraction(below + at_median)
        if budget.fraction(2 * through_median) >= volume:
            break
        below = through_median
    above = budget.fraction(volume - through_median)
    median_residual = budget.fraction(deviation * (below - above) / at_median)
    require(abs(median_residual) <= deviation, "TETRAHEDRAL_WEIGHTED_BALANCE")
    distance = ZERO
    for weight, overlap in volumes.items():
        distance = budget.fraction(distance + abs(weight - median) * overlap)
    return budget.fraction(deviation * distance), median, median_residual


def _weighted_qoi(donors, moments, fields, amounts, candidate_amounts, target, tolerance, budget):
    # Include omitted receivers with weight zero. Together the overlap
    # regions partition each donor up to zero volume.
    donor_groups = {donor: {} for donor in fields}
    for (donor, receiver), (volume, _) in moments.items():
        weight = target.weights.get(receiver, ZERO)
        group = donor_groups[donor]
        group[weight] = budget.fraction(group.get(weight, ZERO) + volume)
    radius = ZERO
    witnesses = {}
    for donor, group in sorted(donor_groups.items()):
        bound, median, median_residual = _donor_weighted_radius(
            group, donors.volumes[donor], fields[donor].deviation, budget,
        )
        radius = budget.fraction(radius + bound)
        witnesses[donor] = {"median_weight": _wire(median),
                            "upper_endpoint_median_residual": _wire(median_residual),
                            "inventory_error_radius": _wire(bound)}
    nominal = candidate = ZERO
    for cell, weight in target.weights.items():
        nominal = budget.fraction(nominal + weight * amounts[cell])
        candidate = budget.fraction(candidate + weight * candidate_amounts[cell])
    difference = abs(budget.fraction(candidate - nominal))
    lower = max(ZERO, budget.fraction(difference - radius))
    upper = budget.fraction(difference + radius)
    if upper <= tolerance:
        status = "QOI_WITHIN_TOLERANCE"
    elif lower > tolerance:
        status = "QOI_OUTSIDE_TOLERANCE"
    else:
        status = "INCONCLUSIVE_SUBCELL_VARIATION"
    # Negating all donor residuals attains the lower endpoint. Scaling the
    # same residual fields reaches every intermediate value.
    return {"status": status, "nominal_value": _wire(nominal), "candidate": _wire(candidate),
            "attainable_value_interval": [_wire(budget.fraction(nominal - radius)),
                                          _wire(budget.fraction(nominal + radius))],
            "absolute_error_interval": [_wire(lower), _wire(upper)],
            "endpoint_witnesses": witnesses}


def _report(donors, receivers, moments, fields, submitted, *, intensive, target, tolerance, budget):
    amounts = dict.fromkeys(receivers.volumes, ZERO)
    radii = amounts.copy()
    weights = []
    for (source, dest), (volume, first_moments) in sorted(moments.items()):
        f = fields[source]
        center = donors.centers[source]
        centered = tuple(budget.fraction(m - volume*x) for m, x in zip(first_moments, center, strict=True))
        mass = budget.fraction(volume*f.mean + mesh._dot(f.gradient, centered))
        # The mean-zero residual integrates to opposite amounts on the overlap
        # and its complement. Aggregate all tets of a cell before bounding it.
        radius = budget.fraction(f.deviation * min(volume, donors.volumes[source] - volume))
        require(mass >= radius >= 0, "TETRAHEDRAL_NONNEGATIVE_RECONSTRUCTION")
        amounts[dest] = budget.fraction(amounts[dest] + mass)
        radii[dest] = budget.fraction(radii[dest] + radius)
        weights.append({"source": source, "destination": dest, "volume_m3": _wire(volume),
                        "first_moments_m4": [_wire(x) for x in first_moments],
                        "nominal_inventory": _wire(mass), "inventory_error_bound": _wire(radius)})
    inventory = ZERO
    for cell, field in fields.items():
        inventory = budget.fraction(inventory + field.mean*donors.volumes[cell])
    destination, errors, candidate_amounts = {}, {}, {}
    mapped_inventory = candidate_inventory = ZERO
    for cell, mass in amounts.items():
        mapped_inventory = budget.fraction(mapped_inventory + mass)
        scale = receivers.volumes[cell] if intensive else Fraction(1)
        center = budget.fraction(mass/scale)
        radius = budget.fraction(radii[cell]/scale)
        difference = abs(submitted[cell] - center)
        lower = max(ZERO, budget.fraction(difference - radius))
        upper = budget.fraction(difference + radius)
        errors[cell] = lower, upper
        destination[cell] = {"volume_m3": _wire(receivers.volumes[cell]), "nominal_value": _wire(center),
                             "value_interval": [_wire(center-radius), _wire(center+radius)],
                             "candidate": _wire(submitted[cell]), "absolute_error_interval": [_wire(lower), _wire(upper)]}
        candidate_amounts[cell] = submitted[cell]*scale
        candidate_inventory = budget.fraction(candidate_inventory + candidate_amounts[cell])
    require(inventory == mapped_inventory, "TETRAHEDRAL_OPERATOR_CONSERVATION")
    if isinstance(target, InventoryTarget):
        qoi = _weighted_qoi(donors, moments, fields, amounts, candidate_amounts, target, tolerance, budget)
        local = _local_accuracy(errors, target.cell_tolerance)
        if local["status"] == "LOCAL_ERROR_OUTSIDE_TOLERANCE":
            status = local["status"]
        elif qoi["status"] == "QOI_OUTSIDE_TOLERANCE" or local["status"] == "ALL_CELLS_WITHIN_TOLERANCE":
            status = qoi["status"]
        else:
            status = local["status"]
        target_report = {"qoi": qoi}
    else:
        lower, upper = errors[target]
        if upper <= tolerance:
            status = "QOI_WITHIN_TOLERANCE"
        elif lower > tolerance:
            status = "QOI_OUTSIDE_TOLERANCE"
        else:
            status = "INCONCLUSIVE_SUBCELL_VARIATION"
        local = _local_accuracy(errors, tolerance)
        target_report = {}
    if candidate_inventory != inventory:
        status = "CANDIDATE_NOT_CONSERVATIVE"
    return {"status": status, "destination": destination, "overlaps": weights,
            "local_accuracy": local, **target_report,
            "source_inventory": _wire(inventory), "candidate_inventory": _wire(candidate_inventory),
            "candidate_inventory_imbalance": _wire(candidate_inventory-inventory),
            "maximum_cell_absolute_error_interval": [_wire(max(e[i] for e in errors.values())) for i in (0, 1)],
            "global_inventory_reconstruction_error": "0/1", "local_intervals_are_marginal": True}


def _dimensions(unit, intensive):
    axes = list(unit_type(unit))
    density, inventory = axes.copy(), axes.copy()
    if intensive:
        inventory[0] += 3
    else:
        density[0] -= 3
    gradient = density.copy()
    gradient[0] -= 1
    for dim in (density, inventory, gradient):
        unit_type(dim)
    return density, inventory, gradient


def evaluate(request, *, adopted_digest, attachments, limits=None):
    """Recompute from the separately selected request and all five pinned originals."""
    budget = Budget(limits)
    require(type(request) is bytes and len(request) <= budget.limits.bytes, "BYTE_LIMIT")
    require(raw_digest(request) == adopted_digest and isinstance(attachments, Mapping), "TETRAHEDRAL_REQUEST_PIN")
    q = decode(request, budget.limits)
    _fields(q, ("format", *FILES, *READING, "target", "maximum_absolute_error"), "TETRAHEDRAL_REQUEST")
    require(q["format"] in (REQUEST, WEIGHTED_REQUEST) and q["representation"] in (INTENSIVE, EXTENSIVE),
            "TETRAHEDRAL_REPRESENTATION")
    _label(q["quantity"])
    weighted = q["format"] == WEIGHTED_REQUEST
    target = q["target"]
    if weighted:
        target = parse_weighted_target(target, budget.limits.input_integer_bits)
    else:
        _label(target)
    _digest(q["frame"])
    _digest(q["epoch"])
    tolerance = rational(q["maximum_absolute_error"], budget.limits.input_integer_bits)
    require(tolerance >= 0, "TETRAHEDRAL_TOLERANCE")
    intensive = q["representation"] == INTENSIVE
    density_unit, inventory_unit, gradient_unit = _dimensions(q["unit"], intensive)
    parsed = {}
    total_bytes = len(request)
    for role in FILES:
        pin = q[role]
        _digest(pin)
        if pin not in parsed:
            raw = attachments.get(pin)
            require(type(raw) is bytes, "TETRAHEDRAL_ORIGINAL")
            total_bytes += len(raw)
            require(total_bytes <= budget.limits.bytes, "BYTE_LIMIT")
            require(raw_digest(raw) == pin, "TETRAHEDRAL_ORIGINAL")
            parsed[pin] = decode(raw, budget.limits)
    domain, source, destination, field, candidate = (parsed[q[role]] for role in FILES)
    require(all(type(d) is dict for d in (domain, source, destination)) and
            all(domain.get(k) == source.get(k) == destination.get(k) for k in COORDINATES) and
            all(domain.get(k) == q[k] for k in ("frame", "epoch")), "TETRAHEDRAL_COORDINATES")
    region, donors, receivers = (_partition(d, i == 0, budget) for i, d in enumerate((domain, source, destination)))
    # Domain equality is proved independently of agreement between the two meshes.
    mesh.overlay(region.elements, donors.elements, budget)
    moments = overlay_moments(donors.elements, receivers.elements, budget)
    _fields(field, ("format", *READING, "source_grid", "reconstruction", "value_scale", "density_unit", "gradient_unit", "rows"),
            "TETRAHEDRAL_FIELD")
    _fields(candidate, ("format", *READING, "source_field", "destination_grid", "value_scale", "rows"), "TETRAHEDRAL_CANDIDATE")
    require(field["format"] == FIELD and field["reconstruction"] == RECONSTRUCTION and candidate["format"] == CANDIDATE
            and field["source_grid"] == q["source_grid"] and candidate["source_field"] == q["field"]
            and candidate["destination_grid"] == q["destination_grid"] and
            all(canonical(doc[k]) == canonical(q[k]) for doc in (field, candidate) for k in READING),
            "TETRAHEDRAL_FIELD_BINDING")
    require(field["value_scale"] == candidate["value_scale"] == VALUE_SCALE, "TETRAHEDRAL_VALUE_SCALE")
    require(unit_type(field["density_unit"]) == tuple(density_unit) and unit_type(field["gradient_unit"]) == tuple(gradient_unit),
            "TETRAHEDRAL_RECONSTRUCTION_UNIT")
    values = _values(field["rows"], donors, donor=True, intensive=intensive, budget=budget)
    submitted = _values(candidate["rows"], receivers, donor=False, intensive=intensive, budget=budget)
    require(target.weights.keys() <= submitted.keys() if weighted else target in submitted, "TETRAHEDRAL_TARGET")
    assessment = _report(donors, receivers, moments, values, submitted, intensive=intensive,
                         target=target, tolerance=tolerance, budget=budget)
    if weighted:
        assessment["qoi"]["unit"] = inventory_unit
    return {"format": WEIGHTED_RESULT if weighted else RESULT, "request_digest": adopted_digest,
            "originals": {k: q[k] for k in FILES},
            **{k: q[k] for k in (*READING, "target", "maximum_absolute_error")}, **{k: domain[k] for k in COORDINATES},
            "reconstruction": RECONSTRUCTION, "value_scale": VALUE_SCALE, "density_unit": density_unit, "gradient_unit": gradient_unit,
            "inventory_unit": inventory_unit, "domain_volume_m3": _wire(region.volumes["domain"]),
            "coverage_up_to_zero_volume": True, "nonnegative_under_adopted_envelopes": True,
            "source_reconstruction_empirically_established": False, "pointwise_or_face_flux_verified": False,
            "empirical_qualification_established": False, "native_kernel_checked": False, **assessment}


def evaluate_source(value, store, request):
    q = decode(request)
    require(type(q) is dict and all(q.get(role) == value[name] for role, name in SOURCE_PINS.items())
            and all(canonical(q.get(k)) == canonical(value[k]) for k in TARGET_FIELDS),
            "SCIENTIFIC_TETRAHEDRAL_TRANSFER_TARGET")
    return evaluate(request, adopted_digest=raw_digest(request), attachments=store)
