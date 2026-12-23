"""Lower the admitted native archive operation without reading any data."""

from scicert.campaign.scientific_provenance import ClockWindow, Source
from scicert.core.errors import VerificationError

from .ast import LanguageError
from .modules import _expression_path
from .scientific_forecast_opening import lower_archive_opening, opening_datasets
from .scientific_forecast_vintages import POLICY
from .scientific_source_observation import SOURCE_FORMAT as SOURCE_OBSERVATION, lower_source_archive
from .scientific_support import budget, elements, fields, label, need
from .studies.forecast_grib import N_I, N_J, Product
from .studies.forecast_policy import HOUR, LEGACY_CLOCK, StormAllocation

FORMAT = "scicert-scientific-native-gfs/1"
PROJECTED_FORMAT = "scicert-scientific-projected-raster/1"
_PROJECTED = "projected-raster-polygon/1"
_MAX_CELLS = 20000
_MAX_VALUES = 60000


def _dataset(node, rows, *, kind):
    path = _expression_path(node)
    need(path is not None and len(path) == 1 and path[0] in rows and rows[path[0]]["category"] == "dataset",
         "ARCHIVE_REFERENCE", "select a declared dataset", node)
    row = rows[path[0]]
    need("source_contract" in row and row["data_role"] == "issue", "ARCHIVE_ROLE",
         "archive inputs need an immutable issue-time source contract", node)
    material = Source.from_wire(row["source_contract"])
    if kind is not None:
        need(material.kind == kind, "ARCHIVE_ROLE", f"select a source declared as {kind}", node)
    return row["identity"], material


def _window(node):
    endpoints = elements(node)
    need(len(endpoints) == 2, "ARCHIVE_CLOCK", "name two UTC epoch seconds", node)
    return [budget(point) for point in endpoints]


def _projected(node, rows, cutoff):
    spec = fields(node, {"format", "issue_utc_s", "support_utc_s", "raster", "boundary", "quality"})
    issue = budget(spec["issue_utc_s"])
    first, end = _window(spec["support_utc_s"])
    need(cutoff is not None and cutoff <= issue and first <= end, "ARCHIVE_CLOCK",
         "an adopted cutoff, issue, and ordered UTC support are required", spec["support_utc_s"])
    raster, native = _dataset(spec["raster"], rows, kind=None)
    boundary, geometry = _dataset(spec["boundary"], rows, kind="configuration")
    need(raster != boundary and native.original != geometry.original and native.consumer == geometry.consumer,
         "ARCHIVE_PAIR", "select distinct raster and boundary originals for one consumer", node)
    if native.kind == "forecast":
        need(issue <= first and native.validity == ClockWindow(first, end), "ARCHIVE_SUPPORT",
             "a forecast raster must cover the exact requested valid time", spec["raster"])
    if native.kind == "observation":
        need(native.event is not None and native.event.earliest <= first <= end <= native.event.latest and end <= cutoff,
             "ARCHIVE_SUPPORT", "an observed raster must cover the requested pre-cutoff support", spec["raster"])
    for material, operand in ((native, "raster"), (geometry, "boundary")):
        if material.kind == "configuration" and material.validity is not None:
            need(material.validity.earliest <= first <= end <= material.validity.latest, "ARCHIVE_SUPPORT",
                 "the configuration's valid time must cover the requested support", spec[operand])
    quality = [label(item) for item in elements(spec["quality"])]
    need(0 < len(quality) <= 128 and quality == sorted(set(quality))
         and all(len(item) <= 128 and item.isprintable() and item == item.strip() for item in quality),
         "ARCHIVE_QUALITY", "declare the sorted native quality flags to admit", spec["quality"])
    return {"format": PROJECTED_FORMAT, "status": "OPEN_CUSTODY", "raster": raster, "boundary": boundary,
            "cutoff_utc_s": cutoff, "issue_utc_s": issue, "support_utc_s": [first, end], "quality": quality,
            "dependencies": sorted((raster, boundary))}


def _edition(node, rows, cutoff, cursor, cap):
    spec = fields(node, {"message", "index", "run", "start_hour", "end_hour", "first", "stop", "object_size"})
    message, data = _dataset(spec["message"], rows, kind="forecast")
    index, inventory = _dataset(spec["index"], rows, kind="forecast")
    numbers = {key: budget(term) for key, term in spec.items() if key not in {"message", "index"}}
    try:
        product = Product.from_wire(numbers)
    except VerificationError as error:
        raise LanguageError("SCI_RSI_ARCHIVE_PRODUCT", "invalid native GRIB2 accumulation range", node.span) from error
    start, end = product.support.wire()
    need(cursor <= start < end <= cap and product.run <= cutoff, "ARCHIVE_SUPPORT",
         "list disjoint supported products in issue-time order", node)
    scope = ClockWindow(start, end)
    need(message != index and data.original != inventory.original
         and (data.provider, data.consumer, data.family, data.version)
         == (inventory.provider, inventory.consumer, inventory.family, inventory.version)
         and data.validity == scope == inventory.validity, "ARCHIVE_PAIR",
         "the data and index must name one provider edition and the same valid support", node)
    return {"message": message, "index": index, "native_product": numbers, "support_utc_s": [start, end]}, data, inventory


def lower_archive(node, rows, cutoff, *, system=None, method=None, observables=()):
    kinds = [item["value"] for item in node.get("members", ()) if item["name"] == "format"]
    if len(kinds) == 1 and kinds[0].kind == "string":
        if kinds[0]["value"] == _PROJECTED:
            return _projected(node, rows, cutoff)
        if kinds[0]["value"] == SOURCE_OBSERVATION:
            return lower_source_archive(node, rows, cutoff, observables)
    spec = fields(node, {"format", "issue_utc_s", "support_utc_s", "products", "cells"},
                  {"area_map", "angular", "storm_allocation", "revision_policy", "opening_state", "conservative_run"})
    need(not {"area_map", "angular"} <= spec.keys(), "ARCHIVE_SUPPORT", "choose one GFS spatial operation", node)
    need(label(spec["format"]) == "gfs-grib2/1", "ARCHIVE_FORMAT", "select the native GFS GRIB2 adapter", spec["format"])
    issue = budget(spec["issue_utc_s"])
    left, right = _window(spec["support_utc_s"])
    conservative = "conservative_run" in spec
    need(cutoff is not None and cutoff <= issue and left < right and (issue <= left or conservative), "ARCHIVE_CLOCK",
         "the issue must precede target support and any antecedent forcing needs an enrolled reservoir run", spec["support_utc_s"])
    cells = [budget(value) for value in elements(spec["cells"])]
    products = elements(spec["products"])
    need(0 < len(cells) <= _MAX_CELLS and cells[-1] < N_I * N_J and cells == sorted(set(cells)),
         "ARCHIVE_CELLS", "select sorted, distinct native cells within the grid", spec["cells"])
    need(len(cells) * len(products) <= _MAX_VALUES, "ARCHIVE_LIMIT", "request a bounded grid and time selection", node)
    selected, dependencies, originals = [], set(), []
    versioned = "revision_policy" in spec
    if versioned:
        need(label(spec["revision_policy"]) == POLICY and bool(products), "ARCHIVE_VINTAGE_POLICY",
             "select the latest complete consumer-ready edition policy for a nonempty roster", spec["revision_policy"])
    cursor = left
    for row in products:
        alternatives = elements(fields(row, {"revisions"})["revisions"]) if versioned else [row]
        need(0 < len(alternatives) <= 16, "ARCHIVE_VINTAGE_ROSTER", "declare one through sixteen ordered editions", row)
        group, vintages, prior, previous_ready = [], set(), None, None
        for member in alternatives:
            edition, data, index = _edition(member, rows, cutoff, cursor, right)
            if versioned:
                scope = data.provider, data.consumer, data.family, edition["native_product"]["run"], data.validity
                if prior is not None:
                    need(scope == prior, "ARCHIVE_VINTAGE_SUPPORT",
                         "editions must describe the same provider, originating run, consumer and target support", member)
                prior = scope
                declared = data.version_available, index.version_available
                if all(clock is not None for clock in declared):
                    latest = max(clock.latest for clock in declared)
                    need(previous_ready is None or previous_ready <= latest, "ARCHIVE_VINTAGE_ORDER",
                         "the declared clocks contradict the signed oldest-to-newest edition order", member)
                    previous_ready = max(0 if previous_ready is None else previous_ready,
                                         *(clock.earliest for clock in declared))
                need(data.version not in vintages and not ({edition["message"], edition["index"]} & dependencies),
                     "ARCHIVE_VINTAGE_ROSTER", "each edition needs distinct nodes and a distinct version within the product", member)
                vintages.add(data.version)
            group.append(edition)
            dependencies.update((edition["message"], edition["index"]))
            originals.extend((data, index))
        support = group[0]["support_utc_s"]
        selected.append({"support_utc_s": support, "revisions": group} if versioned else group[0])
        cursor = support[1]
    area = None
    if "area_map" in spec:
        area, _ = _dataset(spec["area_map"], rows, kind="configuration")
        need(area not in dependencies, "ARCHIVE_REFERENCE", "select a distinct registered area map", spec["area_map"])
        dependencies.add(area)
    angular = {}
    if "angular" in spec:
        operands = fields(spec["angular"], {"geometry", "review"})
        geometry, outline = _dataset(operands["geometry"], rows, kind="configuration")
        review, qualification = _dataset(operands["review"], rows, kind="configuration")
        area_scope = qualification.validity
        need(geometry != review and outline.original != qualification.original
             and outline.consumer == qualification.consumer and outline.provider != qualification.provider
             and not {geometry, review} & dependencies
             and all(item.provider != qualification.provider and item.consumer == qualification.consumer
                     and item.original not in {outline.original, qualification.original} for item in originals),
             "ARCHIVE_ANGULAR_REVIEW", "use a distinct independent geometry review and exact issue consumer", spec["angular"])
        need(area_scope is not None and area_scope.earliest <= left < right <= area_scope.latest,
             "ARCHIVE_ANGULAR_TIME", "the review scope must cover the requested forecast window", operands["review"])
        if outline.validity is not None:
            need(outline.validity.earliest <= left < right <= outline.validity.latest,
                 "ARCHIVE_ANGULAR_TIME", "the geometry must apply throughout the requested window", operands["geometry"])
        dependencies.update((geometry, review))
        angular = {"angular": {"geometry": geometry, "review": review}}
    storm = {}
    if "storm_allocation" in spec:
        rule = StormAllocation.from_source(spec["storm_allocation"], LEGACY_CLOCK)
        need(all(end - first == HOUR * rule.clock.cycle_hours for first, end in
                 (item["support_utc_s"] for item in selected)), "ARCHIVE_STORM_SUPPORT",
             "allocate only complete original six-hour amounts", spec["storm_allocation"])
        spatial_count = len(cells) + int(bool(area or angular))
        need(spatial_count * len(selected) * len(rule.members) * (len(rule.break_hours) - 1) <= _MAX_VALUES,
             "ARCHIVE_LIMIT", "bound the total source storm allocation outputs", spec["storm_allocation"])
        native_rule = rule.wire()
        native_rule.pop("clock")
        native_rule["contract"] = "scicert-native-complete-storm/1"
        storm = {"storm_allocation": native_rule}
    opening = {}
    if "opening_state" in spec:
        term = spec["opening_state"]
        need(versioned, "FORECAST_OPENING_REVISION", "enroll the opening original in the signed native cutoff inventory", term)
        selected_opening = lower_archive_opening(term, rows, system=system, cutoff=cutoff, issue=issue)
        opening_nodes = opening_datasets(selected_opening)
        need(opening_nodes.isdisjoint(dependencies), "FORECAST_OPENING_SOURCE",
             "enroll distinct antecedent and forecast weather originals", term)
        dependencies.update(opening_nodes)
        opening = {"opening_state": selected_opening}
    run = {}
    if conservative:
        from .scientific_reservoir_forecast import lower_run

        term = spec["conservative_run"]
        need(bool(opening) and versioned and area is not None and not storm, "RESERVOIR_INPUTS",
             "bind an admitted opening, complete native vintage inventory and adopted area map with no temporal allocation", term)
        run["conservative_run"] = lower_run(term, rows, system=system, method=method, observables=observables,
                                            opening=opening["opening_state"], schedule=[left, right],
                                            products=selected, issue=issue, area_node=area)
    return {"format": FORMAT, "status": "OPEN_CUSTODY", "issue_utc_s": issue,
            "support_utc_s": [left, right], "cutoff_utc_s": cutoff, "products": selected,
            "cells": cells, "area_map": area, "dependencies": sorted(dependencies), **angular, **storm, **opening, **run,
            **({"revision_policy": POLICY} if versioned else {})}
