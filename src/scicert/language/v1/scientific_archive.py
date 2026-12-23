"""Open only source-bound scientific archive operands under forecast custody."""

from dataclasses import replace

from scicert.campaign.scientific_provenance import ClockWindow, Source
from scicert.core.codec import canonical, decode, raw_digest
from scicert.core.errors import VerificationError, require
from scicert.evidence.attestations import require_independent_reviewer
from scicert.numerics.rational import format_q

from .compiler import validate_compilation
from .scientific_access import scientific_asset_reader
from .scientific_archive_contract import FORMAT, PROJECTED_FORMAT
from .scientific_forecast_opening import ANTECEDENT_FORMAT, open_issue_state
from .scientific_forecast_producer import ARCHIVE_RECEIPT as RECEIPT, procedure_identity
from .scientific_forecast_vintages import edition_identity, editions
from .scientific_reservoir_forecast import AREA_ORIGINAL as _AREA, propagate
from .scientific_source_observation import ARCHIVE_FORMAT as SOURCE_OBSERVATION, execute_source_observation
from .studies.archive_support import AreaMap, Trace, Window, aggregate, open_prediction_archive
from .studies.forecast_angular import open_angular_projection
from .studies.forecast_grib import GRID, Product, predict
from .studies.forecast_policy import StormAllocation
from .studies.projected_raster import project_raster

_UNIT = "kg/m^2"
_MAX_AREA = 4 * 1024 * 1024
_CUSTODY = {"slots", "inventory", "access", "adopter", "adoption", "author", "forecast_receipts"}
_CUSTODY_OPEN = {"SCI_RSI_FORECAST_OPEN", "SCI_RSI_FORECAST_EXCLUDED_LATE", "SCI_RSI_CUTOFF_OPEN",
                 "SCI_RSI_FORECAST_VINTAGE_RETROSPECTIVE_RECEIPT", "SCI_RSI_SOURCE_OBSERVATION_RETROSPECTIVE_RECEIPT",
                 "CUSTODY_UNKNOWN", "CUSTODY_UNAVAILABLE",
                 "CUSTODY_REQUESTED", "CUSTODY_RESTRICTED"}


def _root(graph):
    nodes = {row["identity"]: row for row in graph["nodes"]}
    root = nodes[graph["study"]]
    prediction = [edge["producer"] for edge in root["reference_sites"] if edge["field"] == "prediction"]
    require(len(prediction) == 1 and nodes[prediction[0]]["category"] == "experiment", "SCI_RSI_ARCHIVE_ROOT")
    row = nodes[prediction[0]]
    request = row.get("archive")
    require(type(request) is dict and request["format"] in {FORMAT, PROJECTED_FORMAT, SOURCE_OBSERVATION}
            and request["status"] == "OPEN_CUSTODY",
            "SCI_RSI_ARCHIVE_NOT_DECLARED")
    require(set(request["dependencies"]) <= {edge["identity"] for edge in row["dependencies"]},
            "SCI_RSI_ARCHIVE_UNBOUND_DEPENDENCY")
    return row, nodes


def _area(reader, node, material, cutoff, cells):
    archive = open_prediction_archive(reader, node, material, cutoff=cutoff)
    require(len(archive.raw) <= _MAX_AREA, "SCI_RSI_ARCHIVE_AREA_SIZE")
    recipe = decode(archive.raw)
    require(type(recipe) is dict and recipe.keys() == {"format", "map"} and recipe["format"] == _AREA
            and canonical(recipe) == archive.raw, "SCI_RSI_ARCHIVE_AREA_ORIGINAL")
    area = AreaMap.from_wire(recipe["map"])
    require(area.grid == GRID and {index for index, _ in area.intersections} <= set(cells),
            "SCI_RSI_ARCHIVE_AREA_GRID")
    return area, archive


def _adopt_area(sample, original):
    ready = None
    if sample.availability is not None:
        ready = ClockWindow(max(sample.availability.earliest, original.availability.earliest),
                            max(sample.availability.latest, original.availability.latest))
    return replace(sample, availability=ready, trace=Trace.record(
        "adopted_area_map", {"area_map_original": original.wire()}, [sample],
    ))


def _retain(sample, trace):
    trace[sample.identity] = {"sample": sample.wire(), "trace": decode(sample.trace.payload)}
    return sample


def _coverage(scheduled, request, products):
    # Do not omit a scheduled endpoint when the product series has a gap.
    rows = [Window(*item["support_utc_s"]) for item in request["products"]]
    gaps, cursor = [], scheduled.start
    for support in rows:
        if cursor < support.start:
            gaps.append([cursor, support.start])
        cursor = support.end
    if cursor < scheduled.end:
        gaps.append([cursor, scheduled.end])
    return {"scheduled_support_utc_s": scheduled.wire(), "product_supports_utc_s": [row.wire() for row in rows],
            "gaps_utc_s": gaps, "product_outcomes": products,
            "unread_supports_utc_s": [item["support_utc_s"] for item in products if item["status"] == "OPEN_PRODUCT"]}


def _receipt(value):
    return {**value, "receipt_sha256": raw_digest(canonical(value))}


def _projected(reader, request, nodes, original, input_reads):
    raster, boundary = request["raster"], request["boundary"]
    try:
        result = project_raster(reader, raster_node=raster, boundary_node=boundary,
                                raster_source=Source.from_wire(nodes[raster]["source_contract"]),
                                boundary_source=Source.from_wire(nodes[boundary]["source_contract"]),
                                cutoff=request["cutoff_utc_s"], support=Window(*request["support_utc_s"]),
                                quality=request["quality"])
    except VerificationError as error:
        if error.code not in _CUSTODY_OPEN:
            raise
        return _receipt({**original, "status": "OPEN_INPUT_AVAILABILITY", "reason": error.code,
                         "scope": "declared_archive_operation"})
    trace = {}
    native = {str(index): _retain(sample, trace).identity for index, sample in result.native.items()}
    target = _retain(result.target, trace).identity
    return _receipt({**original, "status": "OPEN_SPATIAL_SUPPORT" if result.target.bounds is None else "ARCHIVE_VALUES_REBUILT",
                     "scope": "authorized_archive_values_and_declared_supports", "spatial_status": result.area_status,
                     "native_cells": native, "projected_mean": target, "target_area_m2": format_q(result.target_area_m2),
                     "covered_area_m2": format_q(result.supported_area_m2), "geometry_warrant_established": False,
                     "input_reads": input_reads, "traces": trace})


def _angular(reader, request, nodes, custody, scheduled):
    selection = request["angular"]
    geometry, review = selection["geometry"], selection["review"]
    outline = Source.from_wire(nodes[geometry]["source_contract"])
    qualification = Source.from_wire(nodes[review]["source_contract"])
    issuers = custody["access"]["trust"].issuers
    producers = {outline.provider, custody["author"]}
    originals = {geometry, *(key for product in editions(request) for key in (product["message"], product["index"]))}
    for key in originals:
        producers.add(Source.from_wire(nodes[key]["source_contract"]).provider)
        asset = custody["inventory"].statement(custody["slots"][key])["asset"]
        if asset["producer"] is not None:
            producers.add(asset["producer"])
    require(qualification.provider in issuers and all(name in issuers for name in producers),
            "SCI_RSI_ARCHIVE_ANGULAR_ISSUER")
    require_independent_reviewer(issuers, qualification.provider, *producers)
    return open_angular_projection(reader, geometry_node=geometry, geometry_source=outline,
                                  review_node=review, review_source=qualification, cutoff=request["cutoff_utc_s"],
                                  support=scheduled, products=tuple(Window(*item["support_utc_s"])
                                                                    for item in request["products"]))


def _open_receipt(original, request, status, *, reason=None):
    body = {**original, "status": status, "scope": "declared_archive_operation"}
    if reason is not None:
        body["reason"] = reason
    if "revision_policy" in request:
        scheduled = Window(*request["support_utc_s"])
        unknown = [{"status": "OPEN_PRODUCT", "support_utc_s": group["support_utc_s"], "reason": reason or status}
                   for group in request["products"]]
        body["coverage"] = _coverage(scheduled, request, unknown)
    return _receipt(body)


def execute_archive(source, artifact, *, custody=None, dependencies=()):
    """Return an OPEN request or execute one source-bound archive operation."""
    artifact = validate_compilation(source, artifact, dependencies)
    graph = artifact["scientific"]
    row, nodes = _root(graph)
    request = row["archive"]
    subject = {"compilation_sha256": artifact["identity"], "experiment_sha256": row["identity"],
               "archive_request_sha256": raw_digest(canonical(request)), "source_sha256": raw_digest(source)}
    original = {"format": RECEIPT, "subject": subject, "cutoff_utc_s": request["cutoff_utc_s"],
                "issue_utc_s": request["issue_utc_s"], "forecast_established": False}
    versioned = "revision_policy" in request
    if custody is None:
        return _open_receipt(original, request, "OPEN_CUSTODY")
    allowed = _CUSTODY | {"vintage_snapshot"} if versioned else _CUSTODY
    require(type(custody) is dict and _CUSTODY <= custody.keys() <= allowed, "SCI_RSI_ARCHIVE_CUSTODY_SCOPE")
    if versioned and custody.get("vintage_snapshot") is None:
        return _open_receipt(original, request, "OPEN_VINTAGE_SNAPSHOT", reason="vintage_snapshot_missing")
    try:
        open_adopted = scientific_asset_reader(source, artifact, dependencies=dependencies, phase="predict",
                                               root=row["identity"], **custody)
    except VerificationError as error:
        if error.code not in _CUSTODY_OPEN:
            raise
        return _open_receipt(original, request, "OPEN_INPUT_AVAILABILITY", reason=error.code)
    input_reads = []

    def reader(node):
        raw, evidence = open_adopted(node)
        fields = ("plan", "selection", "access_head", "original", "at", "checked_at", "basis", "trust",
                  "compilation", "node", "phase", "forecast_readiness")
        recorded = {key: evidence[key] for key in fields}
        if versioned:
            declared = Source.from_wire(nodes[node]["source_contract"])
            recorded["source_authority"] = {"provider": declared.provider, "consumer": declared.consumer}
            recorded["source_lineage"] = sorted(declared.lineage)
        input_reads.append(recorded)
        return raw, evidence

    if request["format"] == PROJECTED_FORMAT:
        return _projected(reader, request, nodes, original, input_reads)
    cutoff, issue = request["cutoff_utc_s"], request["issue_utc_s"]
    if request["format"] == SOURCE_OBSERVATION:
        observation = nodes[request["observation"]]["observation"]["source_response"]
        custody_access = custody["access"]
        trust, journal, clock = (custody_access[key] for key in ("trust", "journal", "clock"))
        package = observation["response"]["component"]
        basis = {observation["response_sha256"], package["source_sha256"], package["definition_sha256"]}
        _, _, withdrawn = journal.snapshot()
        require(basis.isdisjoint(trust.withdrawn | trust.advisories | withdrawn),
                "SCI_RSI_SOURCE_OBSERVATION_WITHDRAWN")
        selected = execute_source_observation(reader, observation, nodes, cutoff=cutoff)
        for entry in input_reads:
            readiness = entry["forecast_readiness"]
            basis.update({entry["node"], entry["selection"], readiness["source"], *entry["basis"], *readiness["evidence"]})
        _, _, withdrawn = journal.snapshot()
        require(trust.fresh(clock(), custody_access["max_age"])
                and basis.isdisjoint(trust.withdrawn | trust.advisories | withdrawn),
                "SCI_RSI_SOURCE_OBSERVATION_WITHDRAWN")
        return _receipt({**original, "scope": "authenticated_source_observation", "status": selected["status"],
                         "observation": selected, "input_reads": input_reads})
    opening = {}
    if "opening_state" in request:
        enrollment = request["opening_state"]
        if enrollment.get("format") == ANTECEDENT_FORMAT:
            from .scientific_antecedent_opening import open_issue_state as open_antecedent

            opening["opening_state"] = open_antecedent(
                reader, enrollment, nodes, cutoff=cutoff, trust=custody["access"]["trust"], author=custody["author"])
        else:
            source_contract = Source.from_wire(nodes[enrollment["dataset"]]["source_contract"])
            opening["opening_state"] = open_issue_state(reader, enrollment, source_contract, cutoff=cutoff)
    scheduled = Window(*request["support_utc_s"])
    cells = request["cells"]
    trace, products, mapped = {}, [], []
    native = {index: [] for index in cells}
    area, area_original, angular = None, None, None
    spatial_reason = None
    if "angular" in request and request["products"]:
        try:
            angular = _angular(reader, request, nodes, custody, scheduled)
        except VerificationError as error:
            if error.code not in _CUSTODY_OPEN:
                raise
            spatial_reason = error.code
    if request["area_map"] is not None and request["products"]:
        dataset = request["area_map"]
        area, area_original = _area(reader, dataset, Source.from_wire(nodes[dataset]["source_contract"]), cutoff, cells)
    storm = StormAllocation.from_compiled(request["storm_allocation"]) if "storm_allocation" in request else None
    storm_identity = raw_digest(canonical(request["storm_allocation"])) if storm is not None else None
    choices = open_adopted.choices if versioned else (None,) * len(request["products"])
    for selection, choice in zip(request["products"], choices, strict=True):
        if choice is not None:
            if choice["edition"] is None:
                products.append({"status": "OPEN_PRODUCT", "reason": choice["reason"],
                                 "support_utc_s": selection["support_utc_s"]})
                continue
            selection = next(item for item in selection["revisions"] if edition_identity(item) == choice["edition"])
        product = Product.from_wire(selection["native_product"])
        message, sidecar = selection["message"], selection["index"]
        try:
            loaded = predict(reader, data_node=message, index_node=sidecar,
                             data_source=Source.from_wire(nodes[message]["source_contract"]),
                             index_source=Source.from_wire(nodes[sidecar]["source_contract"]),
                             product=product, indices=cells, cutoff=cutoff, issue=issue,
                             antecedent="conservative_run" in request and product.support.start < issue)
        except VerificationError as error:
            if error.code not in _CUSTODY_OPEN | {"GFS_ARCHIVE_DECODER_UNAVAILABLE"}:
                raise
            products.append({"status": "OPEN_PRODUCT", "reason": error.code, "support_utc_s": product.support.wire()})
            continue
        for index, sample in loaded.cells.items():
            native[index].append(_retain(sample, trace))
        outcome = {"status": "DECODED_ORIGINAL", "support_utc_s": product.support.wire(),
                   "cells": [sample.identity for sample in loaded.cells.values()]}
        if choice is not None:
            outcome.update(vintage_sha256=choice["edition"], native_operands=[message, sidecar])
        basin_sample = None
        if area is not None:
            basin = _retain(loaded.project(area)["basin"], trace)
            adopted = _retain(_adopt_area(basin, area_original), trace)
            mapped.append(adopted)
            basin_sample = adopted
            outcome["area_mean"] = adopted.identity
        if angular is not None:
            projected = _retain(angular.project(loaded.cells, product.support), trace)
            mapped.append(projected)
            basin_sample = projected
            outcome["area_mean"] = projected.identity
        if storm is not None:
            def allocate(sample, name, shares):
                return [_retain(item, trace).identity for item in
                        storm.split_amount(sample, shares, member=name, policy_sha256=storm_identity)]

            outcome["storm_members"] = {
                name: {"native": {str(cell): allocate(sample, name, shares) for cell, sample in loaded.cells.items()},
                       "basin": None if basin_sample is None else allocate(basin_sample, name, shares)}
                for name, shares in storm.members
            }
        products.append(outcome)
    cumulative = {}
    for index, samples in native.items():
        selected = aggregate(samples, support=scheduled, location=f"{GRID}:{index}", unit=_UNIT, sampling="amount")
        cumulative[str(index)] = _retain(selected, trace).identity
    basin_accumulation = None
    spatial = "DECLARED_AREA_MEAN" if area is not None else "OPEN_SPATIAL_SUPPORT"
    if area is not None or angular is not None:
        target = area.target if area is not None else angular.target
        total = aggregate(mapped, support=scheduled, location=target, unit=_UNIT, sampling="amount")
        basin_accumulation = _retain(total, trace).identity
        if angular is not None:
            spatial = "CONDITIONAL_ANGULAR_CATCHMENT_ENCLOSURE" if total.bounds is not None else "OPEN_SPATIAL_SUPPORT"
    incomplete = any(trace[pin]["sample"]["bounds"] is None for pin in cumulative.values())
    scope = "authorized_archive_values_and_declared_supports"
    angular_status = ({"geometry_warrant_established": False, "spatial_reason": spatial_reason}
                      if "angular" in request else {})
    storm_status = ({"storm_allocation_sha256": storm_identity,
                     "storm_scope": "conditional_on_declared_temporal_allocation"} if storm is not None else {})
    vintage_status = {}
    if versioned:
        vintage_status = {"revision_policy": request["revision_policy"], "vintage_snapshot_sha256": open_adopted.snapshot_sha256}
        procedure = procedure_identity(row, nodes, graph["helper_identity"])
        if procedure is not None:
            vintage_status["forecast_procedure_sha256"] = procedure
    numerical = {}
    if "conservative_run" in request:
        selected_area = area.wire() if area is not None else None
        numerical["conservative_run"] = propagate(request["conservative_run"], opening["opening_state"], mapped,
                                                  selected_area, cutoff=cutoff)
        for result in products:
            if result["support_utc_s"][0] < issue:
                result["antecedent_forcing"] = "DATED_ARCHIVED_FORECAST_SCENARIO"
    return _receipt({**original, "status": "OPEN_TIME_SUPPORT" if incomplete else "ARCHIVE_VALUES_REBUILT",
                     "scope": scope, "spatial_status": spatial, "native_accumulation": cumulative,
                     "basin_accumulation": basin_accumulation, "coverage": _coverage(scheduled, request, products),
                     "input_reads": input_reads, "traces": trace, **angular_status, **storm_status, **vintage_status, **opening, **numerical})
