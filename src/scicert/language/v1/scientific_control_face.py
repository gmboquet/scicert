"""Two homogeneous control regions with one shared, possibly translating face."""

from fractions import Fraction
from math import prod

from .ast import export
from .compiler import digest
from .exact_wire import format_rational as wire, parse_rational as read
from .scientific_schedule import ExactInterval
from .scientific_spatial import common_chart, common_footprint
from .scientific_support import _coordinate, elements, fields, label, need
from .types import unit_info


def _width(law, normal, site):
    domain = law["support"]
    mappings, chart = common_chart(domain["frame"])
    axes = common_footprint(domain["space"], mappings)["index_axes"]
    axis = axes[chart["nominal"]["common_axes"].index(normal)]
    width, high = map(read, axis["cell_width_m"])
    need(width == high and width > 0, "CONTINUUM_WIDTH",
         "a two-region operator needs exact positive physical widths", site)
    return axis["count"] * width


def _amount(velocity, left, right, diffusivity, distance, measure):
    # Integrated across the face, per unit time. Both terms use outward-from-first coordinates.
    return measure * (max(velocity, 0) * left + min(velocity, 0) * right
                      + diffusivity * (left - right) / distance)


def _opening(laws, widths, measure, speed, diffusivity, distance, topology, site):
    first, second = [[read(x) / (measure * width) for x in law["opening"]["value_si"]]
                     for law, width in zip(laws, widths, strict=True)]
    # Coefficients of the two means are nonnegative and nonpositive, respectively.
    bounds = (_amount(speed, first[0], second[1], diffusivity, distance, measure),
              _amount(speed, first[1], second[0], diffusivity, distance, measure))
    a, b = map(read, topology["opening_outward_from_si"])
    need(max(a, bounds[0]) <= min(b, bounds[1]), "CONTINUUM_OPENING",
         "the proposed transport and declared outward opening intervals are disjoint", site)
    return {"predicted_outward_si": [wire(x) for x in bounds],
            "declared_outward_si": [wire(a), wire(b)],
            "agreement": "SAME_POINT" if a == b == bounds[0] == bounds[1] else "OPEN_INTERVAL_COMPATIBILITY"}


def _geometry(slabs, widths, face, speed, measure, site):
    whole = [ExactInterval.read(s["time"]) for s in slabs]
    start = whole[0].start
    location = read(face["position_m"][0])
    records = []
    for slab in whole:
        data = []
        for t in (slab.start, slab.end):
            shift = speed * (t - start)
            first, second = widths[0] + shift, widths[1] - shift
            need(min(first, second) > 0, "CONTINUUM_INVERSION",
                 "a translating face must leave both control regions strictly positive", site)
            data.append({"time_s": wire(t), "position_m": wire(location + face["outward_sign"] * shift),
                         "region_measure_si": [wire(measure*first), wire(measure*second)]})
        swept = measure * speed * (slab.end - slab.start)
        records.append({"start": data[0], "end": data[1],
                        "swept_measure_si": [wire(swept), wire(-swept)]})
    return records


def transport(node, method, laws):
    """Lower constant normal advection, scalar diffusion and exact face motion."""
    by_name = {edge["name"]: edge for edge in method["interfaces"]}
    selected, result = set(), []
    moving = method["kind"] == "translating_shared_integral"
    for site in elements(node):
        spec = fields(site, {"interface", "velocity", "diffusivity", "face_speed"})
        name = label(spec["interface"])
        need(name in by_name and name not in selected, "CONTINUUM_INTERFACE",
             "select each shared transport operator once", site)
        selected.add(name)
        entry = by_name[name]
        pair = [laws[key] for key in entry["conserved_laws"]]
        topology = entry["topology"]
        velocity = _coordinate(spec["velocity"], list(unit_info("m/s")[0]))
        motion = _coordinate(spec["face_speed"], list(unit_info("m/s")[0]))
        diff = _coordinate(spec["diffusivity"], list(unit_info("m^2/s")[0]))
        need(diff >= 0, "CONTINUUM_DIFFUSIVITY", "diffusivity must be nonnegative", spec["diffusivity"])
        need((moving and len(by_name) == 1 and motion != 0) or (not moving and motion == 0),
             "CONTINUUM_MOTION", "translation requires one moving interface and two otherwise fixed boxes", site)
        face = topology["source_face"]
        widths = [_width(law, face["axis"], site) for law in pair]
        measure = prod((read(a["cell_width_m"][0])*a["count"] for a in face["tangential"].values()),
                       start=Fraction(1))
        separation = sum(widths) / 2
        relative = velocity - motion
        opening = _opening(pair, widths, measure, relative, diff, separation, topology, site)
        first = measure * (max(relative, 0) + diff / separation)
        second = measure * (min(relative, 0) - diff / separation)
        body = {"interface": entry["edge"], "normal_from": entry["residual"]["terms"][0]["endpoint"],
                "law_order": entry["conserved_laws"], "widths_m": [wire(w) for w in widths],
                "measure_dimension_power": len(face["tangential"]) + 1, "face_measure_si": wire(measure),
                "centroid_separation_m": wire(separation), "normal_speed_m_s": wire(velocity),
                "face_speed_m_s": wire(motion), "relative_speed_m_s": wire(relative),
                "diffusivity_m2_s": wire(diff),
                "opening": opening, "trajectory": _geometry(method["slabs"], widths, face, motion, measure, site),
                "trace": {"basis": "extensive_amount_over_current_region_measure",
                          "outward_coefficients_si": [wire(first), wire(second)],
                          "source_trace": "OPEN_AUTHORED_OUTPUT_MINUS_TRANSPORT",
                          "receiver_trace": "OPEN_RECEIVER_PLUS_TRANSPORT"},
                "advective_upwind": "first" if relative > 0 else "second" if relative < 0 else "none",
                "regime": "OPEN_HOMOGENEOUS_REGIONS_AND_LINEAR_GRADIENT",
                "at": export(site.span)}
        result.append({**body, "identity": digest(body)})
    need(selected == by_name.keys(), "CONTINUUM_INTERFACE",
         "every coupled face needs a specified transport law", node)
    return result
