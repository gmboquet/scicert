"""Condition GFS angular area bounds on separately admitted catchment and review originals."""

from dataclasses import dataclass
from fractions import Fraction

from scicert.campaign.scientific_provenance import ClockWindow, Source, is_pin
from scicert.core.budget import Budget
from scicert.core.codec import canonical, decode
from scicert.core.errors import require
from scicert.numerics.angular_area import AngularRectangle, angular_grid_overlaps, area_bounds
from scicert.numerics.rational import format_q, rational

from .archive_support import OpenedArchive, Sample, Trace, Window, open_prediction_archive
from .forecast_grib import GRID, N_I, N_J

GEOMETRY_FORMAT = "scicert-angular-catchment/1"
REVIEW_FORMAT = "scicert-angular-catchment-review/1"
REGISTRATION = "gfs-centered-meridian-parallel-midpoints/1"
_MAX_REGIONS = 256
_MAX_CLIPPED_RECTS = 40000
_MAX_BYTES = 1024 * 1024


def _body(original, format_name, fields):
    require(0 < len(original.raw) <= _MAX_BYTES, "ANGULAR_ORIGINAL_SIZE")
    body = decode(original.raw)
    require(type(body) is dict and body.keys() == {"format", *fields} and body["format"] == format_name
            and canonical(body) == original.raw, "ANGULAR_ORIGINAL_FORMAT")
    return body


def _surface(row):
    require(type(row) is dict, "ANGULAR_SURFACE")
    if row.get("kind") == "sphere":
        require(row.keys() == {"kind", "radius_m"}, "ANGULAR_SURFACE")
        major = minor = rational(row["radius_m"], max_bits=128)
    else:
        require(row.keys() == {"kind", "semi_major_m", "semi_minor_m"}
                and row["kind"] == "oblate_geodetic_ellipsoid", "ANGULAR_SURFACE")
        major = rational(row["semi_major_m"], max_bits=128)
        minor = rational(row["semi_minor_m"], max_bits=128)
    require(0 < minor <= major, "ANGULAR_SURFACE_AXES")
    return major, minor


def _regions(rows, budget):
    require(type(rows) is list and 0 < len(rows) <= _MAX_REGIONS
            and all(type(row) is list and len(row) == 4 for row in rows), "ANGULAR_REGION_ROSTER")
    regions = tuple(AngularRectangle(*(rational(item, max_bits=128) for item in row)) for row in rows)
    require(list(regions) == sorted(set(regions)), "ANGULAR_REGION_ROSTER")
    for index, region in enumerate(regions):
        for other in regions[index + 1:]:
            budget.tick()
            require(region.intersection(other) is None, "ANGULAR_REGION_OVERLAP")
    return regions


def _cover(inner, outer, budget):
    for small in inner:
        covered = Fraction(0)
        for large in outer:
            budget.tick()
            shared = small.intersection(large)
            if shared is not None:
                covered += shared.angular_measure()
        require(covered == small.angular_measure(), "ANGULAR_COVER_NESTING")


def _cell_areas(regions, major, minor, budget):
    result, fragments = {}, 0
    for region in regions:
        measure = Fraction(0)
        for index, overlap in angular_grid_overlaps(region, columns=N_I, rows=N_J, budget=budget):
            fragments += 1
            require(fragments <= _MAX_CLIPPED_RECTS, "ANGULAR_CLIP_BUDGET")
            measure += overlap.angular_measure()
            lo, hi = area_bounds(overlap, semi_major=major, semi_minor=minor)
            current = result.get(index, (Fraction(0), Fraction(0)))
            result[index] = budget.fraction(current[0] + lo), budget.fraction(current[1] + hi)
        require(measure == region.angular_measure(), "ANGULAR_GRID_COVERAGE")
    return result


def _name(value):
    return type(value) is str and 0 < len(value) <= 128 and value.isprintable() and value == value.strip()


@dataclass(frozen=True)
class AngularProjection:
    target: str
    geometry: OpenedArchive
    review: OpenedArchive
    surface: dict
    coordinate_reference: str
    products: tuple[Window, ...]
    deviation: Fraction
    inner: dict
    outer: dict
    boundary_original: str
    relation: str

    def project(self, samples, support):
        require(type(support) is Window and support in self.products, "ANGULAR_REVIEW_TIME")
        cells = sorted(self.outer)
        require(self.inner.keys() <= self.outer.keys(), "ANGULAR_COVER_NESTING")
        parents = [samples[cell] for cell in cells if cell in samples]
        for cell in cells:
            if cell in samples:
                sample = samples[cell]
                require(type(sample) is Sample and sample.location == f"{GRID}:{cell}" and sample.support == support
                        and sample.sampling == "amount" and sample.unit == "kg/m^2"
                        and (sample.bounds is None or sample.bounds[0] >= 0), "ANGULAR_GFS_FIELD")
        missing = [cell for cell in cells if cell not in samples or samples[cell].bounds is None]
        area_lo = sum((lo for lo, _ in self.inner.values()), Fraction(0))
        area_hi = sum((hi for _, hi in self.outer.values()), Fraction(0))
        trace = Trace.record("gfs_geographic_catchment_mean_enclosure", {
            "grid": GRID, "registration": REGISTRATION, "target": self.target, "surface": self.surface,
            "coordinate_reference": self.coordinate_reference, "geometry": self.geometry.wire(), "review": self.review.wire(),
            "boundary_original_sha256": self.boundary_original, "geometry_relation": self.relation,
            "unit": "kg/m^2", "support_utc_s": support.wire(), "area_m2": list(map(format_q, (area_lo, area_hi))),
            "pointwise_deviation_kg_m2": format_q(self.deviation), "missing_grid_cells": missing,
            "inner_area_by_cell_m2": [[i, format_q(lo), format_q(hi)] for i, (lo, hi) in sorted(self.inner.items())],
            "outer_area_by_cell_m2": [[i, format_q(lo), format_q(hi)] for i, (lo, hi) in sorted(self.outer.items())],
        }, parents)
        if missing:
            return Sample(support, self.target, "kg/m^2", "amount", None, None, trace, "missing_angular_grid_cell")
        clocks = [self.geometry.availability, self.review.availability, *(item.availability for item in parents)]
        ready = (None if any(clock is None for clock in clocks) else
                 ClockWindow(max(clock.earliest for clock in clocks), max(clock.latest for clock in clocks)))
        if not 0 < area_lo <= area_hi:
            return Sample(support, self.target, "kg/m^2", "amount", None, ready, trace, "open_angular_area_lower_bound")
        lower_values = {cell: max(Fraction(0), samples[cell].bounds[0] - self.deviation) for cell in cells}
        upper_values = {cell: samples[cell].bounds[1] + self.deviation for cell in cells}
        low = sum(lower_values[cell] * area[0] for cell, area in self.inner.items()) / area_hi
        high = sum(upper_values[cell] * area[1] for cell, area in self.outer.items()) / area_lo
        bounds = max(low, min(lower_values.values())), min(high, max(upper_values.values()))
        return Sample(support, self.target, "kg/m^2", "amount", bounds, ready, trace)


def open_angular_projection(reader, *, geometry_node, geometry_source, review_node, review_source,
                            cutoff, support, products):
    require(type(support) is Window and type(products) is tuple and bool(products)
            and all(type(product) is Window and support.start <= product.start < product.end <= support.end
                    for product in products)
            and type(geometry_source) is Source and type(review_source) is Source
            and geometry_node != review_node and geometry_source.original != review_source.original
            and geometry_source.provider != review_source.provider
            and geometry_source.consumer == review_source.consumer and geometry_source.role == review_source.role == "issue"
            and geometry_source.kind == review_source.kind == "configuration", "ANGULAR_CUSTODY_SCOPE")
    geometry = open_prediction_archive(reader, geometry_node, geometry_source, cutoff=cutoff)
    review = open_prediction_archive(reader, review_node, review_source, cutoff=cutoff)
    geo = _body(geometry, GEOMETRY_FORMAT, {"target", "coordinate_reference", "surface", "relation", "boundary_original_sha256",
                                            "inner", "outer"})
    proof = _body(review, REVIEW_FORMAT, {"geometry_sha256", "boundary_original_sha256", "grid", "registration",
                                        "coordinate_reference", "relation", "support_utc_s", "pointwise_deviation_kg_m2",
                                        "product_windows_utc_s", "review_basis_sha256"})
    require(_name(geo["target"]) and is_pin(geo["coordinate_reference"]) and is_pin(proof["review_basis_sha256"])
            and geo["relation"] in ("exact_rectangle_union", "independently_reviewed_inner_outer_cover"), "ANGULAR_GEOMETRY_SCOPE")
    boundary = geo["boundary_original_sha256"]
    if geo["relation"] == "exact_rectangle_union":
        require(boundary is None and geo["inner"] == geo["outer"], "ANGULAR_EXACT_OUTLINE")
        boundary = geometry.source.original
    else:
        require(is_pin(boundary) and boundary in geometry.source.ancestors, "ANGULAR_BOUNDARY_ANCESTRY")
    require((proof["geometry_sha256"], proof["boundary_original_sha256"], proof["grid"], proof["registration"],
             proof["coordinate_reference"], proof["relation"]) == (geometry.source.original, boundary, GRID, REGISTRATION,
                                                                    geo["coordinate_reference"], geo["relation"]),
            "ANGULAR_REVIEW_SUBJECT")
    windows = proof["product_windows_utc_s"]
    require(type(windows) is list and all(type(window) is list and all(type(stamp) is int for stamp in window)
                                         for window in windows)
            and windows == [item.wire() for item in products], "ANGULAR_REVIEW_PRODUCTS")
    span = proof["support_utc_s"]
    require(type(span) is list and len(span) == 2 and all(type(stamp) is int for stamp in span)
            and span[0] <= support.start < support.end <= span[1]
            and review.source.validity == ClockWindow(*span), "ANGULAR_REVIEW_TIME")
    geography_validity = geometry.source.validity
    if geography_validity is not None:
        require(geography_validity.earliest <= support.start < support.end <= geography_validity.latest,
                "ANGULAR_GEOMETRY_TIME")
    deviation = rational(proof["pointwise_deviation_kg_m2"], max_bits=128)
    require(deviation >= 0, "ANGULAR_FIELD_DEVIATION")
    major, minor = _surface(geo["surface"])
    budget = Budget()
    inner, outer = _regions(geo["inner"], budget), _regions(geo["outer"], budget)
    _cover(inner, outer, budget)
    inner_areas = _cell_areas(inner, major, minor, budget)
    outer_areas = inner_areas if inner == outer else _cell_areas(outer, major, minor, budget)
    return AngularProjection(geo["target"], geometry, review, geo["surface"], geo["coordinate_reference"], products,
                             deviation, inner_areas, outer_areas, boundary, geo["relation"])
