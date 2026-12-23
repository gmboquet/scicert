"""Conservative static remap of labelled tetrahedral cells on one physical epoch."""

from collections import defaultdict
from fractions import Fraction
from itertools import product

from scicert.core.budget import Budget
from scicert.core.codec import canonical, decode, raw_digest
from scicert.core.errors import require
from scicert.evidence.vector_observations import _fields, _label
from scicert.language.v1.types import unit_info

from . import spacetime_mesh as mesh
from .rational import format_q, rational
from .tetrahedral_transfer import COORDINATES, _partition


GEOMETRY = "scicert-labelled-tetrahedral-mesh/1"
FIELD = "scicert-labelled-tetrahedral-field/1"
RESULT = "scicert-material-transfer-result/1"
ZERO = Fraction(0)


def _record(raw, members, schema, *, budget):
    document = decode(raw, budget.limits)
    _fields(document, members, "MATERIAL_TRANSFER_FIELDS")
    require(document["format"] == schema and canonical(document) == raw, "MATERIAL_TRANSFER_ORIGINAL")
    return document


def _source_labels(document, volumes):
    material = document["material"]
    require(type(material) is dict and material.keys() == volumes.keys(), "MATERIAL_TRANSFER_MATERIAL_ROSTER")
    for label in material.values():
        _label(label)
    return material


def _polygon(points):
    return tuple(sorted(points))


def _surface_faces(partition):
    faces = defaultdict(list)
    for element in partition.elements:
        for vertices, (normal, _) in zip(element.faces, element.planes, strict=True):
            faces[_polygon(vertices)].append((element.cell, normal))
    return faces


def _aligned(normal, outward):
    return mesh._dot(normal, outward) > 0 and not any(mesh._cross(normal, outward))


def _contacts(document, partition, labels, *, budget):
    faces = _surface_faces(partition)
    roster = {}
    covered = set()
    required = {face for face, uses in faces.items() if len(uses) == 2 and labels[uses[0][0]] != labels[uses[1][0]]}
    contacts = document["contacts"]
    require(type(contacts) is list and len(contacts) <= 512, "MATERIAL_TRANSFER_CONTACT_ROSTER")
    for row in contacts:
        _fields(row, ("id", "left", "right", "vertices", "left_normal", "right_normal", "condition", "basis"),
                "MATERIAL_TRANSFER_CONTACT")
        identifier, left, right = (row[key] for key in ("id", "left", "right"))
        _label(identifier)
        require(identifier not in roster and left in labels and right in labels and labels[left] != labels[right],
                "MATERIAL_TRANSFER_CONTACT_ROSTER")
        require(type(row["vertices"]) is list and len(row["vertices"]) == 3, "MATERIAL_TRANSFER_CONTACT")
        coordinates = _polygon(_vector(vector, budget) for vector in row["vertices"])
        true_faces = faces.get(coordinates, [])
        require(coordinates in required and coordinates not in covered
                and {cell for cell, _ in true_faces} == {left, right},
                "MATERIAL_TRANSFER_CONTACT_GEOMETRY")
        outward = dict(true_faces)
        incoming, outgoing = (_vector(row[key], budget) for key in ("left_normal", "right_normal"))
        require(_aligned(incoming, outward[left]) and _aligned(outgoing, outward[right])
                and _aligned(incoming, tuple(-value for value in outgoing)), "MATERIAL_TRANSFER_CONTACT_NORMAL")
        require(row["condition"] in {"impermeable", "continuous_transfer", "jump_law"} and _pin(row["basis"]),
                "MATERIAL_TRANSFER_CONTACT_LAW")
        covered.add(coordinates)
        roster[identifier] = {"materials": [labels[left], labels[right]],
                              "vertices": [[format_q(value) for value in vector] for vector in coordinates],
                              "condition": row["condition"], "basis": row["basis"], "trace_realization": "OPEN"}
    require(covered == required, "MATERIAL_TRANSFER_CONTACT_UNCOVERED")
    return roster


def _vector(values, budget):
    require(type(values) is list and len(values) == 3, "MATERIAL_TRANSFER_COORDINATE")
    return tuple(rational(value, budget.limits.input_integer_bits) for value in values)


def _pin(value):
    return type(value) is str and len(value) == 71 and value.startswith("sha256:") and all(
        char in "0123456789abcdef" for char in value[7:]
    )


def _source_values(document, quantities, donor, source_digest, *, budget):
    require(document["mesh"] == source_digest and document["quantity"] == quantities["id"]
            and document["representation"] == quantities["representation"], "MATERIAL_TRANSFER_FIELD_BINDING")
    dimension, field_scale = unit_info(document["unit"])
    density_dimension, density_scale = unit_info(document["density_unit"])
    intensive = quantities["representation"] == "intensive"
    require(list(dimension) == quantities["dimension"] and density_dimension == tuple(
        value - (3 if axis == 0 and not intensive else 0) for axis, value in enumerate(dimension)
    ), "MATERIAL_TRANSFER_FIELD_UNIT")
    values = document["cells"]
    require(type(values) is dict and values.keys() == donor.volumes.keys(), "MATERIAL_TRANSFER_FIELD_ROSTER")
    result = {}
    for cell, row in values.items():
        if row is None:
            result[cell] = (None, None)
            continue
        _fields(row, ("bounds", "density_deviation"), "MATERIAL_TRANSFER_FIELD")
        bounds = row["bounds"]
        require(type(bounds) is list and len(bounds) == 2, "MATERIAL_TRANSFER_FIELD")
        left, right = (rational(value, budget.limits.input_integer_bits) * field_scale for value in bounds)
        require(left <= right, "MATERIAL_TRANSFER_FIELD")
        divisor = Fraction(1) if intensive else donor.volumes[cell]
        delta = row["density_deviation"]
        if delta is not None:
            delta = budget.fraction(rational(delta, budget.limits.input_integer_bits) * density_scale)
            require(delta >= 0, "MATERIAL_TRANSFER_FIELD")
        result[cell] = ((budget.fraction(left / divisor), budget.fraction(right / divisor)), delta)
    return result


def _overlaps(donor, receiver, source_material, target_material, *, budget):
    """Reuse exact tetrahedral clipping with explicit partial-support output."""
    pairs, incompatible = {}, {}
    for source, target in mesh.candidates(donor.elements, receiver.elements, budget):
        volume = mesh.intersection(source, target, budget)
        if volume:
            table = pairs if source_material[source.cell] == target_material[target.cell] else incompatible
            key = source.cell, target.cell
            table[key] = budget.fraction(table.get(key, ZERO) + volume)
    return pairs, incompatible


def _components(partition):
    adjacency = {cell: set() for cell in partition.volumes}
    for uses in _surface_faces(partition).values():
        require(len(uses) <= 2, "MATERIAL_TRANSFER_NONMANIFOLD_FACE")
        if len(uses) == 2:
            (left, _), (right, _) = uses
            adjacency[left].add(right)
            adjacency[right].add(left)
    remaining, output = set(adjacency), []
    while remaining:
        pending, component = [min(remaining)], set()
        while pending:
            cell = pending.pop()
            if cell not in component:
                component.add(cell)
                pending.extend(adjacency[cell] - component)
        remaining.difference_update(component)
        output.append(sorted(component))
    return output


def _interval_density(values, *, budget):
    if any(bounds is None or deviation is None for bounds, deviation in values.values()):
        return None
    return budget.fraction(max(max(map(abs, bounds)) + deviation for bounds, deviation in values.values()))


def _receivers(donor, receivers, overlaps, mismatched, values, quantity, geometry, *, budget):
    by_receiver = defaultdict(dict)
    lost_source, occupied = dict(donor.volumes), defaultdict(lambda: ZERO)
    for (source, receiver), volume in overlaps.items():
        by_receiver[receiver][source] = volume
        lost_source[source] = budget.fraction(lost_source[source] - volume)
        occupied[receiver] = budget.fraction(occupied[receiver] + volume)
    conflict = {receiver for _, receiver in mismatched}
    area_error = rational(geometry["overlap_volume_l1_si"])
    volume_error = rational(geometry["receiver_volume_si"])
    density_bound = _interval_density(values, budget=budget) if area_error else ZERO
    reports = {}
    for receiver, measure in receivers.volumes.items():
        coverage = occupied[receiver]
        require(0 <= coverage <= measure, "MATERIAL_TRANSFER_COVERAGE_INTERNAL")
        reason = "INCOMPATIBLE_MATERIAL_OVERLAP" if receiver in conflict else (
            "OPEN_PARTIAL_COVERAGE" if coverage < measure else None)
        lower, upper = ZERO, ZERO
        for source, volume in by_receiver[receiver].items():
            bounds, deviation = values[source]
            part = min(volume, donor.volumes[source] - volume)
            require(part >= 0, "MATERIAL_TRANSFER_COVERAGE_INTERNAL")
            if bounds is None:
                reason = reason or "ABSENT_DONOR_VALUE"
            elif part and deviation is None:
                reason = reason or "OPEN_SUBCELL_VARIATION"
            else:
                radius = (deviation or ZERO) * part
                lower = budget.fraction(lower + volume * bounds[0] - radius)
                upper = budget.fraction(upper + volume * bounds[1] + radius)
        if density_bound is None:
            reason = reason or "OPEN_GEOMETRY_FIELD_BOUND"
        if quantity["representation"] == "intensive" and measure <= volume_error:
            reason = reason or "OPEN_RECEIVER_VOLUME"
        if reason is None:
            radius = budget.fraction(area_error * density_bound)
            lower, upper = lower - radius, upper + radius
            if quantity["representation"] == "intensive":
                possible = [budget.fraction(value / actual) for value, actual in
                            product((lower, upper), (measure - volume_error, measure + volume_error))]
                lower, upper = min(possible), max(possible)
        reports[receiver] = {"volume_si": format_q(measure), "covered_same_material_si": format_q(coverage),
                             "bounds_si": None if reason else [format_q(lower), format_q(upper)],
                             "status": reason or "CONDITIONAL_ENCLOSURE"}
    require(all(gap >= 0 for gap in lost_source.values()), "MATERIAL_TRANSFER_COVERAGE_INTERNAL")
    fully_conserved = not conflict and not any(lost_source.values()) and all(
        occupied[cell] == volume for cell, volume in receivers.volumes.items()
    )
    absent_donor = any(bounds is None for bounds, _ in values.values())
    inventory = None if absent_donor else [format_q(budget.fraction(sum(
        donor.volumes[cell] * bounds[endpoint] for cell, (bounds, _) in values.items()
    ))) for endpoint in (0, 1)]
    return reports, lost_source, fully_conserved, inventory


def _motion(source, receiver, budget):
    result = {}
    for key in sorted(source.keys() | receiver.keys()):
        if key not in source or key not in receiver:
            result[key] = {"status": "OPEN_CONTACT_APPEARANCE_OR_REMOVAL", "translation_m": None}
            continue
        before, after = source[key], receiver[key]
        shifts = {tuple(budget.fraction(rational(b) - rational(a)) for a, b in zip(left, right, strict=True))
                  for left, right in zip(before["vertices"], after["vertices"], strict=True)}
        related = before["materials"] == after["materials"] and len(shifts) == 1
        result[key] = {"status": "EXACT_TRIANGLE_TRANSLATION" if related else "OPEN_CONTACT_DEFORMATION",
                       "translation_m": [format_q(value) for value in next(iter(shifts))] if related else None}
    return result


def evaluate_material_transfer(source_raw, receiver_raw, field_raw, *, quantity, topology, geometry, budget=None):
    """Return material-aware enclosure and a global inventory only on complete coverage."""
    budget = budget or Budget()
    documents = [_record(raw, ("format", "mesh", "material", "contacts"), GEOMETRY, budget=budget)
                 for raw in (source_raw, receiver_raw)]
    source_doc, target_doc = documents
    require(all(type(doc["mesh"]) is dict for doc in documents) and all(
        source_doc["mesh"].get(key) == target_doc["mesh"].get(key) for key in COORDINATES if key != "epoch"
    ) and source_doc["mesh"].get("frame") == geometry["frame"], "MATERIAL_TRANSFER_FRAME")
    require(source_doc["mesh"].get("epoch") == geometry["epoch"]
            and target_doc["mesh"].get("epoch") == topology.get("receiver_epoch", geometry["epoch"]),
            "MATERIAL_TRANSFER_EPOCH")
    donor, receiver = (_partition(doc["mesh"], False, budget) for doc in documents)
    source_material, target_material = (_source_labels(doc, partition.volumes)
                                        for doc, partition in zip(documents, (donor, receiver), strict=True))
    old_contacts, new_contacts = (_contacts(doc, partition, material, budget=budget) for doc, partition, material in
                                  zip(documents, (donor, receiver), (source_material, target_material), strict=True))
    lawful = topology["kind"]
    require(lawful in {"remesh", "declared_topology_change", "tracked_motion"} and _pin(topology["basis"])
            and ("receiver_epoch" in topology) == (lawful == "tracked_motion"), "MATERIAL_TRANSFER_TOPOLOGY")
    contact_motion = _motion(old_contacts, new_contacts, budget)
    if lawful == "tracked_motion":
        require(topology["receiver_epoch"] != geometry["epoch"], "MATERIAL_TRANSFER_EPOCH")
        return {"format": RESULT, "status": "OPEN_PHYSICAL_MOTION", "topology": topology,
                "source_original": raw_digest(source_raw), "receiver_original": raw_digest(receiver_raw),
                "contact": {"source": old_contacts, "receiver": new_contacts}, "motion": contact_motion,
                "mapped_inventory_si": None, "physical_warrants": "OPEN_ADOPTION"}
    material_changed = set(source_material.values()) != set(target_material.values())
    contact_changed = old_contacts != new_contacts
    if lawful == "remesh":
        require(not material_changed and not contact_changed, "MATERIAL_TRANSFER_TOPOLOGY_CHANGED")
    field = _record(field_raw, ("format", "mesh", "quantity", "representation", "unit", "density_unit", "cells"),
                    FIELD, budget=budget)
    values = _source_values(field, quantity, donor, raw_digest(source_raw), budget=budget)
    exact, mismatch = _overlaps(donor, receiver, source_material, target_material, budget=budget)
    reports, gaps, conserved, inventory = _receivers(donor, receiver, exact, mismatch, values, quantity, geometry, budget=budget)
    uncovered = [component for component in _components(receiver)
                 if all(reports[cell]["covered_same_material_si"] == "0/1" for cell in component)]
    rigorous = conserved and all(rational(geometry[key]) == 0 for key in ("overlap_volume_l1_si", "receiver_volume_si"))
    result = {"format": RESULT, "receiver": reports, "quantity": quantity, "topology": topology,
              "source_original": raw_digest(source_raw), "receiver_original": raw_digest(receiver_raw),
              "field_original": raw_digest(field_raw), "declared_geometry_error": geometry,
              "contact": {"source": old_contacts, "receiver": new_contacts},
              "motion_disposition": "DECLARED_TOPOLOGY_CHANGE" if contact_changed else "SAME_EPOCH_GEOMETRY",
              "motion": contact_motion,
              "same_material_overlaps_si": [[a, b, format_q(value)] for (a, b), value in sorted(exact.items())],
              "incompatible_overlaps_si": [[a, b, format_q(value)] for (a, b), value in sorted(mismatch.items())],
              "donor_unaccounted_si": {name: format_q(volume) for name, volume in sorted(gaps.items())},
              "components_without_donor": uncovered, "donor_inventory_si": inventory,
              "mapped_inventory_si": inventory if rigorous else None,
              "status": ("CONDITIONAL_COMPLETE_TRANSFER" if rigorous and all(row["bounds_si"] is not None for row in reports.values())
                         else "OPEN_TRANSFER_BALANCE"), "physical_warrants": "OPEN_ADOPTION"}
    return result
