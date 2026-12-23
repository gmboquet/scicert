"""Conservative remapping over independently triangulated planar space and physical time."""
from collections.abc import Mapping
from dataclasses import dataclass
from fractions import Fraction

from scicert.core.budget import Budget, Limits
from scicert.core.codec import canonical, decode, raw_digest
from scicert.core.errors import require
from scicert.core.types import unit_type
from scicert.evidence.vector_observations import _digest, _fields, _label
from . import remap_surrogate, remap_uncertainty, spacetime_mesh as mesh
from .conservative_remap import assess_overlap
from .moving_grid_transfer import INTENSIVE, EXTENSIVE
from .rational import rational, format_q

REQUEST = "scicert-unstructured-transfer-request/1"
FUNCTIONAL_REQUEST = "scicert-unstructured-transfer-request/2"
DOMAIN = "scicert-planar-spacetime-domain/1"
GRID = "scicert-planar-spacetime-mesh/1"
FIELD = "scicert-spacetime-cell-field/1"
CANDIDATE = "scicert-spacetime-cell-candidate/1"
RESULT = "scicert-unstructured-transfer-result/1"
COORDINATES = ("axes","frame","time_datum","space_unit","time_unit")
READING = ("quantity","representation","unit","window")
FILES = ("domain","source_grid","destination_grid","field","candidate")
SOURCE_FILES = ("domain_digest","source_grid_digest","destination_grid_digest","source_field_digest","candidate_digest")
CONSTANT = "constant-density-on-each-cell-support"
BOUNDED = "cell-mean-with-pointwise-density-deviation"


@dataclass
class Partition:
    elements: list
    volumes: dict
    periods: dict


def _partition(doc, is_domain, window, budget):
    role = "elements" if is_domain else "cells"
    _fields(doc, ("format",*COORDINATES,"vertices",role), "SPACETIME_MESH_FIELDS")
    require(doc["format"] == (DOMAIN if is_domain else GRID) and doc["space_unit"] == "m" and doc["time_unit"] == "s",
            "SPACETIME_COORDINATES")
    _digest(doc["frame"])
    _digest(doc["time_datum"])
    require(type(doc["axes"]) is list and len(doc["axes"]) == 2, "SPACETIME_COORDINATES")
    for axis in doc["axes"]:
        _label(axis)
    require(doc["axes"][0] != doc["axes"][1], "SPACETIME_COORDINATES")
    require(type(doc["vertices"]) is list and len(doc["vertices"]) >= 4, "SPACETIME_VERTICES")
    vertices = []
    for row in doc["vertices"]:
        require(type(row) is list and len(row) == 3, "SPACETIME_VERTICES")
        x,y,t = (rational(s,budget.limits.input_integer_bits) for s in row)
        require(window[0] <= t <= window[1], "SPACETIME_WINDOW")
        vertices.append((x,y,t))
    cells = [{"cell":"domain","elements":doc[role]}] if is_domain else doc[role]
    require(type(cells) is list and cells, "SPACETIME_CELL_INVENTORY")
    elements, volumes, periods, used = [], {}, {}, set()
    for cell in cells:
        _fields(cell, ("cell","elements"), "SPACETIME_CELL")
        name = cell["cell"]
        _label(name)
        require(name not in volumes and type(cell["elements"]) is list and cell["elements"], "SPACETIME_CELL_INVENTORY")
        intervals = []
        volume = Fraction(0)
        for ids in cell["elements"]:
            require(type(ids) is list and len(ids) == 4 and
                    all(type(i) is int and 0 <= i < len(vertices) for i in ids), "SPACETIME_VERTEX_INDEX")
            used.update(ids)
            item = mesh.Element.from_vertices(name,[vertices[i] for i in ids],budget)
            volume = budget.fraction(volume+item.volume)
            elements.append(item)
            intervals.append((item.lower[2],item.upper[2]))
        intervals.sort()
        first,last = intervals[0]
        for start,end in intervals[1:]:
            require(start <= last, "SPACETIME_DISCONTINUOUS_CELL_TIME")
            last = max(last,end)
        periods[name] = first,last
        volumes[name] = volume
    require(len(used) == len(vertices), "SPACETIME_UNUSED_VERTEX")
    if is_domain:
        require(periods["domain"] == tuple(window), "SPACETIME_WINDOW")
    mesh.disjoint(elements,budget)
    return Partition(elements,volumes,periods)


def _values(rows, partition, *, source, budget):
    require(type(rows) is list and len(rows) == len(partition.volumes), "SPACETIME_FIELD_INVENTORY")
    values = {}
    for row in rows:
        _fields(row, ("cell","value","density_deviation") if source else ("cell","value"), "SPACETIME_FIELD_ROW")
        name = row["cell"]
        require(type(name) is str and name in partition.volumes and name not in values, "SPACETIME_FIELD_INVENTORY")
        value = rational(row["value"],budget.limits.input_integer_bits)
        if source:
            delta = rational(row["density_deviation"],budget.limits.input_integer_bits)
            require(delta >= 0, "SPACETIME_DENSITY_DEVIATION")
            values[name] = value,delta
        else:
            values[name] = value
    return values


def _source_values(field, request, donors, density_axes, budget):
    _fields(field, ("format","source_grid","density_unit","reconstruction","rows",*READING), "SPACETIME_FIELD")
    require(field["format"] == FIELD and field["source_grid"] == request["source_grid"]
            and all(canonical(field[key]) == canonical(request[key]) for key in READING), "SPACETIME_FIELD_BINDING")
    require(unit_type(field["density_unit"]) == unit_type(density_axes), "SPACETIME_DENSITY_UNIT")
    values = _values(field["rows"], donors, source=True, budget=budget)
    require(field["reconstruction"] in (CONSTANT, BOUNDED) and (field["reconstruction"] == BOUNDED or
            all(delta == 0 for _, delta in values.values())), "SPACETIME_RECONSTRUCTION")
    return values


def evaluate(request, *, adopted_digest, attachments, limits=None):
    require(type(request) is bytes and raw_digest(request) == adopted_digest and isinstance(attachments,Mapping),
            "SPACETIME_TRANSFER_REQUEST_PIN")
    budget = Budget(limits or Limits())
    q = decode(request,budget.limits)
    functional = type(q) is dict and q.get("format") == FUNCTIONAL_REQUEST
    extra = ("linear_functional",) if functional else ()
    if functional:
        extra += tuple(name for name in ("alternative_source_fields", "surrogate_witness",
                                         "alternative_surrogate_witnesses", "weighted_functionals") if name in q)
    _fields(q, ("format",*FILES,*READING,"target","maximum_absolute_error",*extra), "SPACETIME_TRANSFER_REQUEST")
    require(q["format"] in (REQUEST, FUNCTIONAL_REQUEST) and q["representation"] in (INTENSIVE,EXTENSIVE),
            "SPACETIME_REPRESENTATION")
    _label(q["quantity"])
    _label(q["target"])
    axes = unit_type(q["unit"])
    require(type(q["window"]) is list and len(q["window"]) == 2, "SPACETIME_WINDOW")
    window = [rational(x,budget.limits.input_integer_bits) for x in q["window"]]
    tolerance = rational(q["maximum_absolute_error"],budget.limits.input_integer_bits)
    require(window[0] < window[1] and tolerance >= 0,"SPACETIME_TRANSFER_REQUEST")
    def original(pin):
        _digest(pin)
        raw = attachments.get(pin)
        require(type(raw) is bytes and raw_digest(raw) == pin, "SPACETIME_TRANSFER_ORIGINAL")
        return decode(raw,budget.limits)
    domain, source, destination = (original(q[role]) for role in FILES[:3])
    require(all(type(doc) is dict for doc in (domain,source,destination)) and
            all(domain.get(k) == source.get(k) == destination.get(k) for k in COORDINATES), "SPACETIME_COORDINATES")
    region, donors, receivers = (_partition(doc,i==0,window,budget) for i,doc in enumerate((domain,source,destination)))
    # Proving domain = source and source = destination (up to zero volume)
    # also excludes a common gap shared by both submitted meshes.
    mesh.overlay(region.elements,donors.elements,budget)
    overlaps = mesh.overlay(donors.elements,receivers.elements,budget)
    field, candidate = original(q["field"]), original(q["candidate"])
    _fields(candidate, ("format","destination_grid","source_field","rows",*READING), "SPACETIME_CANDIDATE")
    require(candidate["format"] == CANDIDATE and candidate["destination_grid"] == q["destination_grid"]
            and candidate["source_field"] == q["field"]
            and all(canonical(candidate[k]) == canonical(q[k]) for k in READING), "SPACETIME_FIELD_BINDING")
    intensive = q["representation"] == INTENSIVE
    density_axes,inventory_axes = list(axes),list(axes)
    if intensive:
        inventory_axes[0] += 2
    else:
        density_axes[0] -= 2
    unit_type(inventory_axes)
    inputs = _source_values(field, q, donors, density_axes, budget)
    submitted = _values(candidate["rows"],receivers,source=False,budget=budget)
    require(q["target"] in submitted, "SPACETIME_TARGET")
    donor_durations = {k:b-a for k,(a,b) in donors.periods.items()}
    receiver_durations = {k:b-a for k,(a,b) in receivers.periods.items()}
    assessment = assess_overlap(donors.volumes,receivers.volumes,overlaps,donor_durations,receiver_durations,
                                inputs,submitted,intensive=intensive,duration=window[1]-window[0],target=q["target"],
                                tolerance=tolerance,budget=budget)
    originals = {role: q[role] for role in FILES}
    if functional:
        context = {"source_grid": q["source_grid"], **{k: q[k] for k in READING}}

        def prepare_models(witness, pin, values, suffix=""):
            pair = remap_surrogate.prepare(witness, original, {**context, "source_field": pin}, values, budget)
            originals["reference_mean_map" + suffix] = witness["reference_model_sha256"]
            originals["surrogate_mean_map" + suffix] = witness["surrogate_model_sha256"]
            return pair

        surrogate = None
        if "surrogate_witness" in q:
            surrogate = prepare_models(q["surrogate_witness"], q["field"], inputs)
        roster = q.get("alternative_source_fields", {})
        require(type(roster) is dict, "SPACETIME_TRANSFER_ALTERNATIVES")
        witnesses = q.get("alternative_surrogate_witnesses", {})
        require(type(witnesses) is dict and witnesses.keys() <= roster.keys(),
                "SPACETIME_TRANSFER_ALTERNATIVE_SURROGATES")
        alternatives, selected_fields = {}, {}
        for name, pin in roster.items():
            _label(name)
            _digest(pin)
            budget.tick()
            if pin not in selected_fields:
                selected_fields[pin] = _source_values(original(pin), q, donors, density_axes, budget)
            values = selected_fields[pin]
            pair = prepare_models(witnesses[name], pin, values, f":{name}") if name in witnesses else None
            alternatives[name] = (pin, values, pair)
            originals[f"alternative_source_field:{name}"] = pin

        def project(spec, *, allow_zero=False):
            return remap_uncertainty.project(
                spec, donors.volumes, receivers.volumes, overlaps, donor_durations, receiver_durations,
                inputs, submitted, alternatives=alternatives, surrogate=surrogate, intensive=intensive,
                budget=budget, allow_zero=allow_zero,
            )

        assessment["functional_uncertainty"] = project(q["linear_functional"])
        weighted = q.get("weighted_functionals", {})
        require(type(weighted) is dict, "SPACETIME_TRANSFER_WEIGHTED_FUNCTIONALS")
        weighted_results = {}
        for name, spec in weighted.items():
            budget.tick()
            _label(name)
            _fields(spec, ("coefficients", "coefficient_unit", "maximum_absolute_error"),
                    "SPACETIME_TRANSFER_WEIGHTED_FUNCTIONAL")
            weight_unit = unit_type(spec["coefficient_unit"])
            unit = [received + weight for received, weight in zip(axes, weight_unit, strict=True)]
            unit_type(unit)
            projection = project({
                "coefficients": spec["coefficients"],
                "maximum_absolute_error": spec["maximum_absolute_error"],
                "source_mean_errors": q["linear_functional"]["source_mean_errors"],
            }, allow_zero=True)
            weighted_results[name] = {**projection, "coefficient_unit": spec["coefficient_unit"], "unit": unit}
        if weighted_results:
            assessment["weighted_functional_uncertainty"] = weighted_results
    def supports(partition):
        return {k:{"time_interval":[format_q(t) for t in partition.periods[k]],"area_time":format_q(v)}
                for k,v in partition.volumes.items()}
    return {"format":RESULT,**assessment,"request_digest":adopted_digest,"originals":originals,
            **{k:q[k] for k in (*READING,"target","maximum_absolute_error")}, **{k:domain[k] for k in COORDINATES},
            "density_unit":density_axes,"inventory_unit":inventory_axes,"reconstruction":field["reconstruction"],
            "domain_area_time":format_q(region.volumes["domain"]), "source_support":supports(donors),
            "destination_support":supports(receivers), "overlap_weights":[
                {"source":s,"destination":d,"area_time":format_q(v),"source_fraction":format_q(v/donors.volumes[s]),
                 "destination_fraction":format_q(v/receivers.volumes[d])} for (s,d),v in sorted(overlaps.items())],
            "coverage_up_to_zero_volume":True,"source_means_and_variation_empirically_established":False,
            "component_solver_execution_verified":False,"empirical_qualification_established":False,"native_kernel_checked":False}


def evaluate_source(value, store, request):
    q = decode(request)
    require(type(q) is dict and all(q.get(role) == value[field] for role,field in zip(FILES,SOURCE_FILES,strict=True))
            and all(canonical(q.get(k)) == canonical(value[k]) for k in (*READING,"target","maximum_absolute_error")),
            "SCIENTIFIC_UNSTRUCTURED_TRANSFER_TARGET")
    return evaluate(request,adopted_digest=raw_digest(request),attachments=store)
