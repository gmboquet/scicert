"""Content-bound planar polygon and raster originals with conservative area support."""

from dataclasses import dataclass
from fractions import Fraction

from scicert.campaign.scientific_provenance import ClockWindow, is_pin
from scicert.core.budget import Budget
from scicert.core.codec import canonical, decode, raw_digest
from scicert.core.errors import require
from scicert.numerics.affine_polygon import value
from scicert.numerics.projected_overlaps import raster_overlaps
from scicert.numerics.rational import format_q, rational

from ..types import unit_info
from .archive_support import Sample, Trace, Window, open_prediction_archive

RASTER_FORMAT = "scicert-projected-raster/1"
BOUNDARY_FORMAT = "scicert-projected-polygon/1"
_MAX_BYTES = 4 * 1024 * 1024
_MAX_CELLS = 10000
_MAX_VERTICES = 256


def _vector(data):
    require(type(data) is list and len(data) == 2, "PROJECTED_VECTOR")
    return tuple(rational(item, max_bits=128) for item in data)


def _text(item):
    return type(item) is str and 0 < len(item) <= 128 and item.isprintable() and item == item.strip()


def _original(archive, format_name, fields):
    require(0 < len(archive.raw) <= _MAX_BYTES, "PROJECTED_ORIGINAL_SIZE")
    row = decode(archive.raw)
    require(type(row) is dict and row.keys() == {"format", *fields} and row["format"] == format_name
            and canonical(row) == archive.raw, "PROJECTED_ORIGINAL_FORMAT")
    return row


@dataclass(frozen=True)
class Chart:
    datum: str
    matrix: tuple[tuple[Fraction, Fraction], tuple[Fraction, Fraction]]
    translation: tuple[Fraction, Fraction]
    determinant: Fraction

    @classmethod
    def from_wire(cls, row):
        require(type(row) is dict and row.keys() == {"kind", "datum_sha256", "matrix", "translation_m"}
                and row["kind"] == "projected_cartesian" and is_pin(row["datum_sha256"])
                and type(row["matrix"]) is list and len(row["matrix"]) == 2, "PROJECTED_CHART")
        first, second = map(_vector, row["matrix"])
        determinant = first[0] * second[1] - first[1] * second[0]
        require(determinant != 0, "PROJECTED_CHART_SINGULAR")
        return cls(row["datum_sha256"], (first, second), _vector(row["translation_m"]), determinant)

    def physical(self, point, budget):
        return tuple(value((offset, *axis), point, budget)
                     for offset, axis in zip(self.translation, self.matrix, strict=True))

    def native(self, point, budget):
        x, y = (budget.fraction(coordinate - offset) for coordinate, offset in zip(point, self.translation, strict=True))
        (a, b), (c, d) = self.matrix
        return (budget.fraction((d * x - b * y) / self.determinant),
                budget.fraction((a * y - c * x) / self.determinant))


def _boundary(archive, *, support):
    require(archive.source.kind == "configuration", "PROJECTED_BOUNDARY_SOURCE")
    row = _original(archive, BOUNDARY_FORMAT, {"target", "chart", "rings"})
    require(_text(row["target"]) and type(row["rings"]) is list and bool(row["rings"])
            and all(type(ring) is list and len(ring) >= 3 for ring in row["rings"])
            and sum(map(len, row["rings"])) <= _MAX_VERTICES, "PROJECTED_BOUNDARY")
    validity = archive.source.validity
    if validity is not None:
        require(validity.earliest <= support.start <= support.end <= validity.latest, "PROJECTED_BOUNDARY_TIME")
    return row, Chart.from_wire(row["chart"]), tuple(tuple(map(_vector, ring)) for ring in row["rings"])


def _raster(archive, *, support):
    row = _original(archive, RASTER_FORMAT,
                    {"grid", "chart", "shape", "origin", "spacing", "support_utc_s", "sampling", "unit", "cells"})
    span = row["support_utc_s"]
    require(_text(row["grid"]) and _text(row["unit"]) and type(span) is list
            and all(type(endpoint) is int for endpoint in span) and span == support.wire()
            and row["sampling"] in ("mean", "amount", "point")
            and (support.start == support.end) == (row["sampling"] == "point"), "PROJECTED_RASTER_SUPPORT")
    unit_info(row["unit"])
    source = archive.source
    if source.kind == "forecast":
        require(source.validity == ClockWindow(support.start, support.end), "PROJECTED_RASTER_TIME")
    if source.kind == "configuration" and source.validity is not None:
        require(source.validity.earliest <= support.start <= support.end <= source.validity.latest,
                "PROJECTED_RASTER_TIME")
    if source.kind == "observation":
        require(source.event is not None and source.event.earliest <= support.start <= support.end <= source.event.latest,
                "PROJECTED_RASTER_TIME")
    dimensions = row["shape"]
    require(type(dimensions) is list and len(dimensions) == 2
            and all(type(item) is int and 0 < item <= _MAX_CELLS for item in dimensions)
            and dimensions[0] * dimensions[1] <= _MAX_CELLS and type(row["cells"]) is list
            and len(row["cells"]) == dimensions[0] * dimensions[1], "PROJECTED_RASTER_SHAPE")
    spacing = _vector(row["spacing"])
    require(all(step > 0 for step in spacing), "PROJECTED_RASTER_SPACING")
    return row, Chart.from_wire(row["chart"]), _vector(row["origin"]), spacing


def _cell(archive, row, index, *, support, admitted):
    native = row["cells"][index]
    reason, bounds, deviation = None, None, None
    if native is None:
        reason = "missing_native_cell"
    else:
        require(type(native) is dict and native.keys() == {"quality", "bounds", "subcell_deviation"}
                and _text(native["quality"]), "PROJECTED_RASTER_CELL")
        lower, upper = _vector(native["bounds"])
        require(lower <= upper, "PROJECTED_RASTER_CELL")
        model = native["subcell_deviation"]
        if model is not None:
            require(type(model) is dict and model.keys() == {"maximum", "evidence_sha256"}
                    and is_pin(model["evidence_sha256"]), "PROJECTED_SUBCELL_BOUND")
            deviation = rational(model["maximum"], max_bits=128)
            require(deviation >= 0, "PROJECTED_SUBCELL_BOUND")
        if native["quality"] in admitted:
            bounds = lower, upper
        else:
            reason = "native_quality_not_admitted"
    y, x = divmod(index, row["shape"][1])
    trace = Trace.record("native_projected_raster_cell", {"archive": archive.wire(), "grid": row["grid"],
                         "index": index, "row": y, "column": x, "cell": native, "admitted_quality": list(admitted),
                         "unit": row["unit"], "support_utc_s": support.wire()})
    sample = Sample(support, f'{row["grid"]}:{index}', row["unit"], row["sampling"], bounds,
                    archive.availability, trace, reason)
    return sample, deviation


@dataclass(frozen=True)
class Projection:
    target: Sample
    native: dict[int, Sample]
    target_area_m2: Fraction
    supported_area_m2: Fraction
    area_status: str


def project_raster(reader, *, raster_node, raster_source, boundary_node, boundary_source, cutoff, support, quality):
    """Reconstruct a projected polygon mean from two admitted forecast operands."""
    require(type(support) is Window and type(quality) in (list, tuple) and 0 < len(quality) <= 128
            and all(_text(item) for item in quality) and list(quality) == sorted(set(quality))
            and raster_node != boundary_node and raster_source.original != boundary_source.original
            and raster_source.role == boundary_source.role == "issue", "PROJECTED_ARCHIVE_REQUEST")
    raster = open_prediction_archive(reader, raster_node, raster_source, cutoff=cutoff)
    boundary = open_prediction_archive(reader, boundary_node, boundary_source, cutoff=cutoff)
    row, grid_chart, origin, spacing = _raster(raster, support=support)
    geometry, boundary_chart, rings = _boundary(boundary, support=support)
    require(grid_chart.datum == boundary_chart.datum, "PROJECTED_COMMON_DATUM")
    budget = Budget()
    native_rings = tuple(tuple(grid_chart.native(boundary_chart.physical(point, budget), budget) for point in ring)
                         for ring in rings)
    full, each, overlap = raster_overlaps(native_rings, origin, spacing, row["shape"], budget)
    factor = abs(grid_chart.determinant)
    full_area = budget.fraction(full * factor)
    areas = {index: budget.fraction(part * factor) for index, part in overlap.items()}
    supported_area = budget.fraction(sum(areas.values(), Fraction(0)))
    native, uncertainty, totals = {}, {}, [Fraction(0), Fraction(0)]
    reason = "uncovered_target_area" if supported_area != full_area else None
    subcell_open, cell_missing = False, False
    for index, part in overlap.items():
        sample, deviation = _cell(raster, row, index, support=support, admitted=quality)
        native[index] = sample
        if sample.bounds is None:
            cell_missing = True
        elif part < each and deviation is None:
            subcell_open = True
        else:
            # For a deviation from the true donor mean, the signed integral
            # over the overlap cancels that over the remainder of the donor.
            radius = budget.fraction((deviation or 0) * min(part, each - part))
            uncertainty[index] = budget.fraction(radius * factor)
            for end, sign in enumerate((-1, 1)):
                totals[end] = budget.fraction(totals[end] + part * sample.bounds[end] + sign * radius)
    if reason is None and cell_missing:
        reason = "missing_or_excluded_native_cell"
    if reason is None and subcell_open:
        reason = "unbounded_subcell_variation"
    clocks = raster.availability, boundary.availability
    ready = ClockWindow(max(clock.earliest for clock in clocks), max(clock.latest for clock in clocks))
    bounds = None if reason else tuple(budget.fraction(total / full) for total in totals)
    trace = Trace.record("exact_projected_polygon_overlap_mean", {
        "raster": raster.wire(), "boundary": boundary.wire(), "datum_sha256": grid_chart.datum,
        "target": geometry["target"], "source_chart": row["chart"], "boundary_chart": geometry["chart"],
        "cell_area_m2": format_q(budget.fraction(each * factor)), "target_area_m2": format_q(full_area),
        "covered_area_m2": format_q(supported_area), "intersections_m2": [[i, format_q(a)] for i, a in areas.items()],
        "integral_radii_by_cell": [[i, format_q(r)] for i, r in uncertainty.items()], "unit": row["unit"],
        "area_basis": "declared_exact_projected_cartesian", "support_utc_s": support.wire(),
        "row_major_geometry_sha256": raw_digest(canonical({"shape": row["shape"], "origin": row["origin"],
            "spacing": row["spacing"], "chart": row["chart"]})),
    }, native.values())
    target = Sample(support, geometry["target"], row["unit"], row["sampling"], bounds, ready, trace, reason)
    partial = any(part < each for part in overlap.values())
    status = "OPEN_SUPPORT" if reason else "CONDITIONAL_SUBCELL_ENCLOSURE" if partial else "EXACT_CELL_UNION"
    return Projection(target, native, full_area, supported_area, status)
