"""Source-declared exact geometry import under archive custody."""

from fractions import Fraction
from math import prod
import re

from scicert.campaign.scientific_provenance import Source, is_pin
from scicert.core.codec import canonical, decode, raw_digest
from scicert.core.errors import VerificationError, require

from .compiler import validate_compilation
from .exact_wire import format_rational, parse_rational
from .scientific_support import _coordinate, fields, label, need, unit
from .scientific_spatial import common_chart
from .studies.archive_support import open_prediction_archive
from .studies.geometry import solid
from .types import unit_info


FORMAT = "scicert-scientific-geometry-import/1"
RECEIPT = "scicert-scientific-geometry-read/1"
_MESH = {"step", "iges", "obj", "stl"}
_LENGTH = list(unit_info("m")[0])
_VOLUME = list(unit_info("m^3")[0])
_CUSTODY = {"slots", "inventory", "access", "adopter", "adoption", "author", "forecast_receipts"}


def lower_geometry(node, frame, clock):
    spec = fields(node, {"format", "entity", "unit", "claim", "topology", "tessellation", "repair"})
    name, entity, claim, topology = (label(spec[key]) for key in ("format", "entity", "claim", "topology"))
    chart = unit(spec["unit"])
    need(chart["dimension"] == _LENGTH and frame["kind"] == "cartesian" and len(frame["axes"]) == 3
         and all(axis["unit"]["scale"] == chart["scale"] for axis in frame["axes"]),
         "CAD_UNITS", "geometry file unit must match a complete three-axis Cartesian registration", spec["unit"])
    need(label(spec["repair"]) == "none", "CAD_REPAIR",
         f"{entity} cannot support {claim} with an unverified repair", spec["repair"])
    if name in _MESH:
        selectors = {"step": r"#[1-9][0-9]{0,11}", "iges": r"D[1-9][0-9]{0,11}", "obj": r"entire", "stl": r"entire"}
        need(re.fullmatch(selectors[name], entity) is not None, "CAD_SELECTION",
             f"select the native {name} solid identifier admitted by this adapter", spec["entity"])
        need(claim == "volume" and topology in {"convex", "manifold"}, "CAD_TOPOLOGY",
             f"{entity} needs a checked closed topology to support volume", spec["topology"])
    else:
        need(name == "surface-raster" and entity == "entire" and claim == "surface" and topology == "height_grid",
             "CAD_FORMAT", "a native height grid provides surface samples only", spec["format"])
        need(frame["axes"][2]["basis"] == 2, "CAD_SUPPORT",
             "the height-grid's third file axis must be the registered vertical axis", spec["unit"])
    tessellation = spec["tessellation"]
    if tessellation.kind == "string":
        need(label(tessellation) == "exact", "CAD_TESSELLATION", "select exact source geometry or declare an approximation bound",
             tessellation)
        approximation = None
    else:
        approximation = fields(tessellation, {"volume_error", "distance_error", "warrant"})
        volume = _coordinate(approximation["volume_error"], _VOLUME)
        distance = _coordinate(approximation["distance_error"], _LENGTH)
        original = label(approximation["warrant"])
        need(name in _MESH and min(volume, distance) >= 0 and is_pin(original), "CAD_TESSELLATION",
             "a reconstructed solid requires admissible distance and volume errors and an original warrant", tessellation)
        approximation = {"volume_error_si": format_rational(volume), "distance_error_si": format_rational(distance),
                         "original": original, "status": "OPEN_WARRANT_ADOPTION"}
    return {"format": FORMAT, "adapter": name, "entity": entity, "file_unit": chart, "claim": claim, "frame": frame,
            "clock": clock, "topology": topology, "approximation": approximation, "repair": "none"}


def _measure_geometry(request, original, maps):
    scale = parse_rational(request["file_unit"]["scale"])
    entity, adapter = request["entity"], request["adapter"]
    try:
        measured = solid(original, adapter, scale, topology=request["topology"], entity=entity)
    except ValueError as exc:
        raise VerificationError("SCI_RSI_CAD_BLOCKED_VOLUME", f"{adapter} {entity}: {exc}") from exc
    native_volume = measured["volume"]
    factors = [[bound / scale for bound in axis["magnitude"]] for axis in maps]
    values = [native_volume * prod(axis[end] for axis in factors) for end in (0, 1)]
    uncertainty = request["approximation"]
    diameter_error = Fraction(0)
    if uncertainty is not None:
        radius = parse_rational(uncertainty["volume_error_si"])
        values = [max(Fraction(0), values[0] - radius), values[1] + radius]
        diameter_error = 2 * parse_rational(uncertainty["distance_error_si"])
    extents = []
    for axis, (low, high) in zip(maps, factors, strict=True):
        length = measured["extent"][axis["native_index"]]
        extents.append([format_rational(max(Fraction(0), length * low - diameter_error)),
                        format_rational(length * high + diameter_error)])
    return {"status": "CONDITIONAL_GEOMETRY_ENCLOSURE" if uncertainty is not None else "DECLARED_GEOMETRY",
            "native": measured["native"], "triangles": measured["triangles"], "vertices": measured["vertices"],
            "volume_m3": [format_rational(value) for value in values], "extent_m": extents,
            "volume_warrant": "OPEN" if uncertainty is not None else "MODEL_GEOMETRY_ONLY"}


def _surface_raster(request, original, maps):
    row = decode(original)
    require(type(row) is dict and row.keys() == {"format", "shape", "origin", "spacing", "elevations"}
            and row["format"] == "scicert-native-surface-raster/1" and canonical(row) == original,
            "SCI_RSI_CAD_RASTER_FORMAT")
    shape, heights = row["shape"], row["elevations"]
    require(type(shape) is list and len(shape) == 2 and all(type(n) is int and n > 0 for n in shape)
            and prod(shape) <= 4096 and type(heights) is list and len(heights) == prod(shape), "SCI_RSI_CAD_RASTER_GRID")
    require(all(type(row[key]) is list and len(row[key]) == 2 for key in ("origin", "spacing")), "SCI_RSI_CAD_RASTER_GRID")
    origin, spacing = ([parse_rational(value) for value in row[key]] for key in ("origin", "spacing"))
    require(all(value > 0 for value in spacing), "SCI_RSI_CAD_RASTER_GRID")
    vertical = maps[2]
    slope, offset = vertical["scale"], vertical["origin"]
    result = []
    for index, value in enumerate(heights):
        if value is None:
            result.append({"index": index, "height_m": None})
            continue
        height = parse_rational(value)
        candidates = [height * gain for gain in slope]
        result.append({"index": index, "height_m": [format_rational(min(candidates) + offset[0]),
                                                    format_rational(max(candidates) + offset[1])]})
    return {"status": "OPEN_MISSING_SURFACE_VALUES" if any(value is None for value in heights) else "DECLARED_SURFACE_SAMPLES",
            "native": {"entity": request["entity"], "shape": shape,
                       "origin": [format_rational(value) for value in origin],
                       "spacing": [format_rational(value) for value in spacing]},
            "elevations": result, "support": "row_major_native_lattice"}


def read_geometry(request, original, source):
    """Read only the original preselected for the geometry request."""
    require(request["format"] == FORMAT and type(original) is bytes and 0 < len(original) <= 131072
            and type(source) is Source and source.kind == "configuration" and raw_digest(original) == source.original,
            "SCI_RSI_CAD_ORIGINAL")
    maps, common = common_chart(request["frame"])
    result = (_surface_raster(request, original, maps) if request["adapter"] == "surface-raster"
              else _measure_geometry(request, original, maps))
    return {**result, "original": source.original, "entity": request["entity"], "frame": common,
            "adapter": request["adapter"], "physical_adoption": "OPEN"}


def execute_geometry(source, artifact, *, experiment, dataset, custody=None, dependencies=()):
    """Use the source graph and its ordinary forecast custody to import an enrolled geometry."""
    compiled = validate_compilation(source, artifact, dependencies)
    graph = compiled["scientific"]
    rows = {row["identity"]: row for row in graph["nodes"]}
    root = rows[graph["study"]]
    selected = {edge["producer"] for edge in root["reference_sites"] if edge["field"] == "prediction"}
    require(experiment in selected and dataset in rows and rows[dataset]["category"] == "dataset",
            "SCI_RSI_CAD_GRAPH")
    candidate = rows[experiment]
    require(dataset in {edge["identity"] for edge in candidate["dependencies"]}
            and rows[dataset]["data_role"] == "issue" and "geometry" in rows[dataset]["dataset"]
            and "source_contract" in rows[dataset], "SCI_RSI_CAD_GRAPH")
    request = rows[dataset]["dataset"]["geometry"]
    version = Source.from_wire(rows[dataset]["source_contract"])
    require(version.kind == "configuration", "SCI_RSI_CAD_ORIGINAL")
    receipt = {"format": RECEIPT, "compilation": compiled["identity"], "experiment": experiment, "dataset": dataset,
               "original": version.original, "entity": request["entity"]}
    if custody is None:
        return {**receipt, "status": "OPEN_CUSTODY"}
    require(type(custody) is dict and custody.keys() == _CUSTODY, "SCI_RSI_CAD_CUSTODY")
    from .scientific_access import scientific_asset_reader

    reader = scientific_asset_reader(source, compiled, dependencies=dependencies, phase="predict", root=experiment, **custody)
    cutoff = candidate["availability"]["cutoff_utc_s"]
    archive = open_prediction_archive(reader, dataset, version, cutoff=cutoff)
    result = {**receipt, **read_geometry(request, archive.raw, version), "read": archive.wire()}
    return {**result, "receipt_sha256": raw_digest(canonical(result))}
