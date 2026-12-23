"""Admissible plane-layer geometry and volume mixtures on a Cartesian domain."""

from dataclasses import dataclass
from fractions import Fraction
from math import prod

from scicert.language.typed_ir import SetId

from .ast import LanguageError, Node, export
from .compiler import digest
from .exact_wire import format_rational, parse_rational
from .scientific_schedule import ExactInterval
from .scientific_spatial import _point_bounds, common_chart, common_footprint, native_grid_edges
from .scientific_support import _factor, _identifier, _native_coordinate, _pair, elements, fields, need


FORMAT = "scicert-layered-material-domain/1"
_OUTER = ("native-lower", "native-upper")
_Band = tuple[Fraction, Fraction]


@dataclass(frozen=True)
class _Plane:
    name: str
    coordinate: _Band
    location: Node | None


@dataclass(frozen=True)
class _Constituent:
    name: str
    declared: _Band
    admissible: _Band


@dataclass(frozen=True)
class _Layer:
    name: str
    minimum: Fraction
    composition: list[_Constituent]
    location: Node


def _wire(bounds, node):
    try:
        return [format_rational(value) for value in bounds]
    except LanguageError as error:
        raise LanguageError(error.code, error.message, node.span) from error


def _bounds(entry):
    return tuple(map(parse_rational, entry))


def _planes(nodes, vertical, outer):
    planes = [_Plane(_OUTER[0], (outer[0], outer[0]), None)]
    names = set(_OUTER)
    for node in nodes:
        item = fields(node, {"id", "coordinate"})
        name = _identifier(item["id"], SetId)
        need(name not in names, "LAYER_INTERFACE", f"repeated or reserved interface {name}", item["id"])
        names.add(name)
        limits = _pair(item["coordinate"], lambda value: _native_coordinate(value, vertical))
        planes.append(_Plane(name, limits, item["coordinate"]))
    planes.append(_Plane(_OUTER[1], (outer[1], outer[1]), None))
    return planes


def _composition(node):
    components = {}
    for term in elements(node):
        item = fields(term, {"material", "fraction"})
        name = _identifier(item["material"], SetId)
        need(name not in components, "LAYER_MIXTURE", f"repeated constituent {name}", item["material"])
        lo, hi = _pair(item["fraction"], _factor)
        need(0 <= lo <= hi <= 1, "LAYER_MIXTURE", "volume fractions must lie in [0, 1]", item["fraction"])
        components[name] = lo, hi
    lower = sum(lo for lo, _ in components.values())
    upper = sum(hi for _, hi in components.values())
    need(lower <= 1 <= upper, "LAYER_MIXTURE",
         "the listed constituent bounds must admit fractions with sum exactly one", node)
    return [
        _Constituent(name, (lo, hi), (max(lo, 1 - (upper - hi)), min(hi, 1 - (lower - lo))))
        for name, (lo, hi) in sorted(components.items())
    ]


def _region_specs(nodes, vertical):
    regions = []
    names = set()
    for node in nodes:
        item = fields(node, {"id", "minimum_thickness", "composition"})
        name = _identifier(item["id"], SetId)
        need(name not in names, "LAYER_REGION", f"repeated layer {name}", item["id"])
        names.add(name)
        minimum = _native_coordinate(item["minimum_thickness"], vertical)
        need(minimum > 0, "LAYER_THICKNESS", "each layer needs a strictly positive native thickness",
             item["minimum_thickness"])
        regions.append(_Layer(name, minimum, _composition(item["composition"]), item["minimum_thickness"]))
    return regions


def _admitted_planes(planes, regions):
    """Eliminate the chain inequalities in both directions."""
    lower = [planes[0].coordinate[0]]
    for region, plane in zip(regions, planes[1:], strict=True):
        lo, hi = plane.coordinate
        value = max(lo, lower[-1] + region.minimum)
        need(value <= hi, "LAYER_ORDER",
             f"{plane.name} cannot follow layer {region.name} at its minimum thickness",
             region.location if plane.location is None else plane.location)
        lower.append(value)
    upper = [planes[-1].coordinate[1]]
    for region, plane in zip(reversed(regions), reversed(planes[:-1]), strict=True):
        upper.append(min(plane.coordinate[1], upper[-1] - region.minimum))
    return list(zip(lower, reversed(upper), strict=True))


def lower_layering(node, scope):
    """Compile an exhaustive material partition, conditional on the stated geometry."""
    spec = fields(node, {"interfaces", "regions"})
    frame, footprint, clock = (scope[key] for key in ("frame", "space", "time"))
    need(frame["kind"] == "cartesian" and len(frame["axes"]) == 3
         and footprint["kind"] == "volume" and "index" in footprint, "LAYER_SUPPORT",
         "material layers require a three-axis Cartesian volume lattice", node)
    need(clock["kind"] in {"point", "interval"}, "LAYER_TIME",
         "static layer geometry needs a declared physical clock and epoch", node)
    vertical_index = next(i for i, axis in enumerate(frame["axes"]) if axis["basis"] == 2)
    vertical = frame["axes"][vertical_index]
    outer = native_grid_edges(footprint["index"][vertical_index])
    interface_nodes, region_nodes = (elements(spec[key]) for key in ("interfaces", "regions"))
    need(len(region_nodes) == len(interface_nodes) + 1, "LAYER_TOPOLOGY",
         "list one material region between each consecutive pair of faces in native axis order", spec["regions"])
    planes = _planes(interface_nodes, vertical, outer)
    regions = _region_specs(region_nodes, vertical)
    admitted = _admitted_planes(planes, regions)

    maps, _ = common_chart(frame)
    common = common_footprint(footprint, maps)
    horizontal = common["index_axes"][:2]
    area = tuple(prod(axis["count"] * _bounds(axis["cell_width_m"])[end] for axis in horizontal)
                 for end in (0, 1))
    vertical_map = maps[2]
    magnitude = vertical_map["magnitude"]
    interfaces = []
    for plane, feasible in zip(planes, admitted, strict=True):
        location = node if plane.location is None else plane.location
        interfaces.append({
            "id": plane.name, "declared_coordinate_native": _wire(plane.coordinate, location),
            "admissible_coordinate_native": _wire(feasible, location),
            "coordinate_m": _wire(_point_bounds(feasible, vertical_map["origin"], vertical_map["scale"]), location),
        })

    material_regions, contacts = {}, []
    for i, region in enumerate(regions):
        site = region.location
        start_range, end_range = admitted[i:i + 2]
        thickness_native = (max(region.minimum, end_range[0] - start_range[1]),
                            end_range[1] - start_range[0])
        thickness = tuple(thickness_native[end] * magnitude[end] for end in (0, 1))
        volume = tuple(thickness[end] * area[end] for end in (0, 1))
        material_regions[region.name] = {
            "faces": [planes[i].name, planes[i + 1].name],
            "minimum_thickness_native": _wire((region.minimum,), site)[0],
            "admissible_thickness_native": _wire(thickness_native, site),
            "thickness_m": _wire(thickness, site), "volume_m3": _wire(volume, site),
            "composition": {
                component.name: {
                    "declared_fraction": _wire(component.declared, site),
                    "admissible_fraction": _wire(component.admissible, site),
                    "volume_m3": _wire(tuple(volume[end] * component.admissible[end] for end in (0, 1)), site),
                }
                for component in region.composition
            },
        }
        if i:
            contacts.append({
                "interface": planes[i].name, "regions": [regions[i - 1].name, region.name],
                "outward_cartesian_z": [vertical["sign"], -vertical["sign"]],
            })

    total_volume = tuple((outer[1] - outer[0]) * magnitude[end] * area[end] for end in (0, 1))
    mixture_unknown = any(part.admissible[0] != part.admissible[1]
                          for region in regions for part in region.composition)
    data = {
        "format": FORMAT, "scope": scope, "topology": "closed_cartesian_stack",
        "motion": "static_on_declared_clock_support",
        "vertical_axis": vertical["id"], "axis_order": "increasing_native_coordinate",
        "horizontal_extent_m": horizontal, "horizontal_area_m2": _wire(area, node),
        "volume_m3": _wire(total_volume, node),
        "interfaces": interfaces, "contacts": contacts, "regions": material_regions,
        "region_order": [region.name for region in regions],
        "constraints": [
            "successive_interface_difference_at_least_minimum_thickness",
            "regions_partition_native_column_with_shared_interfaces",
            "fractions_sum_to_one_in_each_region",
            "constituent_volume_is_fraction_times_region_volume",
        ],
        "shape_status": ("BOUNDED_FAMILY" if any(lo != hi for lo, hi in admitted) else "FIXED_NATIVE_SHAPE"),
        "composition_status": "BOUNDED_FAMILY" if mixture_unknown else "FIXED_COMPOSITION",
    }
    return {**data, "identity": digest(data), "at": export(node.span)}


def region_space(node, geometry, clock, time_node):
    name = _identifier(node, SetId)
    need(geometry is not None and name in geometry["regions"], "LAYER_REGION",
         "select a material region on this model's declared geometry", node)
    extent = geometry["scope"]["time"]
    need(clock["kind"] in {"point", "interval"} and clock["clock"] == extent["clock"]
         and clock["epoch"] == extent["epoch"] and ExactInterval.read(extent).covers(ExactInterval.read(clock)),
         "LAYER_TIME", "a material region port or observation must lie on its declared physical clock support", time_node)
    return {"id": name, "kind": "material_region", "geometry": geometry["identity"]}
