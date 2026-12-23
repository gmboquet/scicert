"""Direct, separately versioned NOAA GFS precipitation messages and indexes."""

from dataclasses import dataclass
from datetime import datetime, timezone
from fractions import Fraction
import gzip
from io import BytesIO
from math import isfinite
import re
from types import MappingProxyType
from typing import Mapping
import zlib

from scicert.campaign.scientific_provenance import ClockWindow, Source, is_pin
from scicert.core.errors import VerificationError, require
from scicert.numerics.rational import format_q, rational

from .archive_support import AreaMap, OpenedArchive, Sample, Trace, Window, area_mean, open_prediction_archive

FORMAT = "scicert-gfs-grib2-archive/1"
GRID = "NOAA-GFS-0.25-degree-north-to-south-eastward"
N_I, N_J = 1440, 721
_SIZE = N_I * N_J
_HOUR = 3600
_MAX_MESSAGE = 32 * 1024 * 1024
_MAX_INDEX = 4 * 1024 * 1024
_ROW = re.compile(rb"([1-9][0-9]{0,5}):([0-9]{1,14}):(d=[0-9]{10}:[ -~]{1,1024})")
_GRIB_UNIT = "kg/m^2"


@dataclass(frozen=True)
class Product:
    """A fixed single-message half-open byte range in the exact GFS object."""

    run: int
    start_hour: int
    end_hour: int
    first: int
    stop: int
    object_size: int

    def __post_init__(self):
        require(all(type(value) is int for value in
                    (self.run, self.start_hour, self.end_hour, self.first, self.stop, self.object_size))
                and 0 <= self.run <= 253400832000 and self.run % (6 * _HOUR) == 0
                and 0 <= self.start_hour < self.end_hour <= 384
                and 0 <= self.first < self.stop <= self.object_size <= 10**14 - 1
                and 20 <= self.stop - self.first <= _MAX_MESSAGE, "GFS_ARCHIVE_PRODUCT")

    @classmethod
    def from_wire(cls, data):
        require(type(data) is dict and data.keys() == {"run", "start_hour", "end_hour", "first", "stop", "object_size"},
                "GFS_ARCHIVE_PRODUCT")
        return cls(**data)

    @property
    def support(self):
        return Window(self.run + self.start_hour * _HOUR, self.run + self.end_hour * _HOUR)

    @property
    def cycle(self):
        return datetime.fromtimestamp(self.run, timezone.utc)


def _index(raw):
    require(type(raw) is bytes and 0 < len(raw) <= _MAX_INDEX, "GFS_ARCHIVE_INDEX_SIZE")
    if raw.startswith(b"\x1f\x8b"):
        try:
            with gzip.GzipFile(fileobj=BytesIO(raw), mode="rb") as stream:
                raw = stream.read(_MAX_INDEX + 1)
        except (OSError, EOFError, zlib.error) as error:
            raise VerificationError("GFS_ARCHIVE_INDEX_ENCODING") from error
    require(0 < len(raw) <= _MAX_INDEX, "GFS_ARCHIVE_INDEX_SIZE")
    rows = raw.splitlines()
    require(0 < len(rows) <= 20000, "GFS_ARCHIVE_INDEX_ROSTER")
    results = []
    for line, row in enumerate(rows, 1):
        match = _ROW.fullmatch(row)
        require(match is not None and int(match[1]) == line, "GFS_ARCHIVE_INDEX_ROW")
        results.append((int(match[2]), match[3]))
    return results


def indexed_message(raw, index, product):
    """Check framing, native index, exact accumulation and the selected byte boundaries."""
    require(type(raw) is bytes and type(product) is Product
            and len(raw) == product.stop - product.first and raw[:4] == b"GRIB"
            and raw[7] == 2 and raw[-4:] == b"7777" and int.from_bytes(raw[8:16], "big") == len(raw),
            "GFS_ARCHIVE_GRIB_FRAMING")
    cursor, sections = 16, []
    while cursor < len(raw) - 4:
        require(cursor + 5 <= len(raw) - 4, "GFS_ARCHIVE_GRIB_SECTIONS")
        length = int.from_bytes(raw[cursor:cursor + 4], "big")
        require(5 <= length <= len(raw) - 4 - cursor and len(sections) < 7, "GFS_ARCHIVE_GRIB_SECTIONS")
        sections.append(raw[cursor + 4])
        cursor += length
    require(cursor == len(raw) - 4 and sections in ([1, 3, 4, 5, 6, 7], [1, 2, 3, 4, 5, 6, 7]),
            "GFS_ARCHIVE_GRIB_SECTIONS")
    rows = _index(index)
    offsets = [item[0] for item in rows]
    require(offsets == sorted(set(offsets)) and offsets[0] == 0 and offsets[-1] < product.object_size,
            "GFS_ARCHIVE_INDEX_OFFSETS")
    cycle = product.cycle.strftime("%Y%m%d%H")
    label = f"d={cycle}:APCP:surface:{product.start_hour}-{product.end_hour} hour acc fcst:".encode("ascii")
    matched = [i for i, (_, name) in enumerate(rows) if name == label]
    require(len(matched) == 1, "GFS_ARCHIVE_INDEX_PARAMETER")
    row, = matched
    edges = [*offsets, product.object_size]
    require(edges[row:row + 2] == [product.first, product.stop], "GFS_ARCHIVE_INDEX_RANGE")
    return row + 1


def _cells(indices):
    require(type(indices) in (tuple, list) and 0 < len(indices) <= _SIZE
            and all(type(i) is int and 0 <= i < _SIZE for i in indices)
            and list(indices) == sorted(set(indices)), "GFS_ARCHIVE_GRID_SELECTION")


def _values(raw, product, indices):
    try:
        import eccodes as ec
    except ImportError as error:
        raise VerificationError("GFS_ARCHIVE_DECODER_UNAVAILABLE") from error
    try:
        handle = ec.codes_new_from_message(raw)
    except ec.CodesInternalError as error:
        raise VerificationError("GFS_ARCHIVE_NATIVE_DECODE") from error
    try:
        cycle = product.cycle
        metadata = {"dataDate": int(cycle.strftime("%Y%m%d")), "dataTime": 100 * cycle.hour,
                    "centre": "kwbc", "dataType": "fc", "gridType": "regular_ll", "Ni": N_I, "Nj": N_J,
                    "latitudeOfFirstGridPointInDegrees": 90., "longitudeOfFirstGridPointInDegrees": 0.,
                    "scanningMode": 0, "iDirectionIncrementInDegrees": .25, "jDirectionIncrementInDegrees": .25,
                    "numberOfMissing": 0, "units": "kg m**-2", "stepType": "accum", "typeOfLevel": "surface",
                    "level": 0, "discipline": 0, "parameterCategory": 1, "parameterNumber": 8,
                    "stepUnits": 1, "startStep": product.start_hour, "endStep": product.end_hour}
        for key, value in metadata.items():
            require(ec.codes_get(handle, key) == value, "GFS_ARCHIVE_NATIVE_METADATA", key)
        packing = float(ec.codes_get(handle, "packingError"))
        values = [float(number) for number in ec.codes_get_elements(handle, "values", list(indices))]
        process = tuple(int(ec.codes_get(handle, key)) for key in (
            "subCentre", "typeOfGeneratingProcess", "generatingProcessIdentifier"))
    except ec.CodesInternalError as error:
        raise VerificationError("GFS_ARCHIVE_NATIVE_DECODE") from error
    finally:
        ec.codes_release(handle)
    require(isfinite(packing) and packing >= 0 and len(values) == len(indices)
            and all(isfinite(value) and value >= 0 for value in values), "GFS_ARCHIVE_NATIVE_VALUES")
    return tuple(Fraction.from_float(value) for value in values), Fraction.from_float(packing), process


def _sources(data, index, product):
    required = ClockWindow(product.support.start, product.support.end)
    require(type(data) is Source and type(index) is Source and data.kind == index.kind == "forecast"
            and data.role == index.role == "issue" and data.original != index.original
            and (data.family, data.version, data.provider, data.consumer) ==
            (index.family, index.version, index.provider, index.consumer)
            and data.validity == required == index.validity, "GFS_ARCHIVE_PRODUCT_PAIR")


@dataclass(frozen=True)
class GridRead:
    product: Product
    cells: Mapping[int, Sample]
    process: tuple[int, int, int]

    def __post_init__(self):
        object.__setattr__(self, "cells", MappingProxyType(dict(self.cells)))

    def project(self, area=None):
        """Keep native cells even when a qualified spatial map is absent."""
        if area is None:
            return {"status": "OPEN_SPATIAL_SUPPORT", "basin": None, "cells": self.cells}
        require(type(area) is AreaMap and area.grid == GRID, "GFS_ARCHIVE_PROJECTION_GRID")
        required = {i for i, _ in area.intersections}
        if missing := required - self.cells.keys():
            return {"status": "OPEN_SPATIAL_SUPPORT", "basin": None, "cells": self.cells, "missing_cells": sorted(missing)}
        basin = area_mean({i: self.cells[i] for i in required}, area)
        return {"status": "DECLARED_AREA_MEAN" if basin.bounds is not None else "OPEN_SPATIAL_SUPPORT",
                "basin": basin, "cells": self.cells}


def decode(data, index, product, indices):
    """Decode content-bound originals. Archive metadata is not a consumer receipt."""
    require(type(product) is Product and type(data) is OpenedArchive and type(index) is OpenedArchive,
            "GFS_ARCHIVE_PRODUCT")
    _sources(data.source, index.source, product)
    _cells(indices)
    row = indexed_message(data.raw, index.raw, product)
    values, error, process = _values(data.raw, product, indices)
    ready = (None if data.availability is None or index.availability is None else
             ClockWindow(max(data.availability.earliest, index.availability.earliest),
                         max(data.availability.latest, index.availability.latest)))
    common = {"adapter": FORMAT, "grid": GRID, "message": data.wire(), "index": index.wire(), "index_row": row,
              "byte_range": [product.first, product.stop], "object_size": product.object_size, "run": product.run,
              "native_support": product.support.wire(), "generating_process": list(process), "native_unit": _GRIB_UNIT,
              "packing_allowance": format_q(error)}
    cells = {}
    for cell, value in zip(indices, values, strict=True):
        trace = Trace.record("grib2_native_cell", {**common, "cell": cell, "decoded": format_q(value)})
        cells[cell] = Sample(product.support, f"{GRID}:{cell}", _GRIB_UNIT, "amount",
                             (max(Fraction(0), value - error), value + error), ready, trace)
    return GridRead(product, cells, process)


def water_equivalent(sample, *, water_density_kg_m3, density_basis):
    """Convert accumulated areal mass to depth on the same support."""
    density = rational(water_density_kg_m3)
    require(type(sample) is Sample and sample.unit == _GRIB_UNIT and sample.sampling == "amount"
            and density > 0 and is_pin(density_basis), "GFS_ARCHIVE_WATER_DENSITY")
    trace = Trace.record("liquid_water_equivalent_depth", {"density_kg_m3": format_q(density),
                         "density_basis_sha256": density_basis, "native_unit": _GRIB_UNIT, "output_unit": "m"}, [sample])
    bounds = None if sample.bounds is None else tuple(value / density for value in sample.bounds)
    return Sample(sample.support, sample.location, "m", sample.sampling, bounds, sample.availability, trace, sample.reason)


def predict(reader, *, data_node, index_node, data_source, index_source, product, indices, cutoff, issue,
            antecedent=False):
    """Open a dated forecast or an explicitly selected antecedent forcing scenario."""
    require(type(product) is Product and type(issue) is int and type(cutoff) is int and type(antecedent) is bool
            and 0 <= product.run <= cutoff <= issue and (antecedent or issue <= product.support.start)
            and is_pin(data_node) and is_pin(index_node) and data_node != index_node, "GFS_ARCHIVE_FORECAST_SUPPORT")
    _sources(data_source, index_source, product)
    _cells(indices)
    return decode(open_prediction_archive(reader, data_node, data_source, cutoff=cutoff),
                  open_prediction_archive(reader, index_node, index_source, cutoff=cutoff), product, indices)
