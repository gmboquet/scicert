"""Compile finite moving-interface families on a registered material column."""

from math import prod

from .compiler import digest
from .exact_wire import format_rational as wire, parse_rational as number
from .modules import _expression_path
from .scientific_layering import FORMAT
from .scientific_schedule import ExactInterval
from .scientific_support import (
    _coordinate, _factor, _native_coordinate, _pair, _signed_literal, budget,
    elements, fields, label, need, unit,
)
from .types import unit_info

METHOD = "layer_search/1"


def _check(condition, message, node):
    need(condition, "SHAPE", message, node)


def _distinct(values, node):
    _check(values and len(values) == len(set(values)), "choices must be nonempty and distinct", node)
    return values


def _signed(node):
    sign, value = _signed_literal(node)
    return sign * _factor(value)


def _bases(node, axis, planes):
    result = {}
    for item in elements(node):
        row = fields(item, {"id", "coefficients", "moves"})
        name = label(row["id"])
        _check(name not in result, "duplicate basis", row["id"])
        choices = _distinct([wire(_signed(x)) for x in elements(row["coefficients"])], row["coefficients"])
        moves = {}
        for entry in elements(row["moves"]):
            terms = fields(entry, {"interface", "initial", "final"})
            face = label(terms["interface"])
            _check(face in planes and face not in moves, "select a distinct interior contact", entry)
            moves[face] = [wire(_native_coordinate(terms[key], axis)) for key in ("initial", "final")]
        _check(any(number(x) for pair in moves.values() for x in pair), "empty shape mode", item)
        result[name] = {"choices": choices, "moves": moves}
    _check(0 < len(result) <= 16, "require one to sixteen moving modes", node)
    return result


def _mixtures(node, regions):
    recipes = {}
    for item in elements(node):
        row = fields(item, {"region", "choices"})
        name = label(row["region"])
        _check(name in regions and name not in recipes, "select a distinct region", item)
        choices = []
        for choice in elements(row["choices"]):
            mix = {}
            for pair in elements(choice):
                terms = fields(pair, {"material", "fraction"})
                key = label(terms["material"])
                _check(key not in mix, "repeated constituent", pair)
                mix[key] = wire(_factor(terms["fraction"]))
            _check(mix.keys() == regions[name]["composition"].keys(),
                   "each recipe must list every constituent exactly once", choice)
            _check(all(0 <= number(value) <= 1 for value in mix.values()), "fraction outside [0,1]", choice)
            choices.append(mix)
        _distinct([digest(x) for x in choices], item)
        recipes[name] = choices
    _check(recipes.keys() == regions.keys(), "select a recipe family for each region", node)
    return recipes


def _probes(node, axis, extent, chart, event):
    result = {}
    for item in elements(node):
        row = fields(item, {"id", "role", "at", "span", "radius"})
        key, role = label(row["id"]), label(row["role"])
        _check(key not in result and role in {"fit", "prospective"}, "distinct fit or prospective probe required", item)
        at = _coordinate(row["at"], list(unit_info("s")[0]))
        span = _pair(row["span"], lambda x: _native_coordinate(x, axis))
        radius = _coordinate(row["radius"], chart["dimension"])
        _check(extent.includes(at) and radius >= 0, "probe time or error outside support", item)
        if role == "fit":
            _check(event[0] <= at <= event[1], "fit probe outside the original event time", item)
        result[key] = {"role": role, "at_s": wire(at), "span_native": list(map(wire, span)),
                       "radius_si": wire(radius)}
    _check(2 <= len(result) <= 64 and {x["role"] for x in result.values()} == {"fit", "prospective"},
           "use one fixed fit split and at least one unobserved probe", node)
    _distinct([(x["at_s"], *x["span_native"]) for x in result.values()], node)
    return result


def lower(props, rows):
    _check("domain" in props and not {"prior", "diagnostics"}.intersection(props),
           "layer search requires a model domain and explicit finite choices", props["method"])
    model = rows[_expression_path(props["domain"])[0]]
    shape = model["model"].get("geometry", {})
    _check(shape.get("format") == FORMAT, "use a registered layered model", props["domain"])
    scope = shape["scope"]
    axis = next(x for x in scope["frame"]["axes"] if x["id"] == shape["vertical_axis"])
    stamp = scope["time"]
    _check(stamp["kind"] == "interval" and stamp["clock"] == "utc" and stamp["epoch"] == "unix",
           "the moving family needs a UTC interval in Unix seconds", props["domain"])
    extent = ExactInterval.read(stamp)
    _check(extent.end > extent.start, "the two shape epochs must be distinct", props["domain"])
    inputs = elements(props["data"])
    _check(len(inputs) == 1, "one adopted fit original is required", props["data"])
    data = rows[_expression_path(inputs[0])[0]]
    source, layout = data.get("source_contract", {}), data["dataset"]
    _check(source and source["kind"] == "observation" and source.get("event")
           and data["data_role"] in {"issue", "training"} and layout["time"]["clock"] == "utc",
           "bind pre-issue fit observations with known event times", props["data"])
    _check(layout["frame"]["id"] == scope["frame"]["id"]
           and (layout["frame"]["kind"] == "nominal" or layout["frame"] == scope["frame"]),
           "fit and model frame disagree", props["data"])
    p = fields(props["parameters"], {"bases", "mixtures", "materials", "unit", "laws", "probes"})
    chart = unit(p["unit"])
    _check(layout["measurement"] is None and not layout["uncertainty"] and "geometry" not in layout
           and "shared_calibration" not in layout,
           "supply calibrated fit bands in the probe table without a second observation layout", props["data"])
    materials = {}
    for item in elements(p["materials"]):
        pair = fields(item, {"material", "value"})
        key, value = label(pair["material"]), _coordinate(pair["value"], chart["dimension"])
        _check(key not in materials and value > 0, "give each constituent one positive response", item)
        materials[key] = wire(value)
    regions, faces = shape["regions"], shape["interfaces"]
    _check(2 <= len(regions) <= 32 and len(materials) <= 32 and set(materials) == {k for r in regions.values() for k in r["composition"]},
           "declare every constituent in a stack of two to 32 regions", p["materials"])
    bases = _bases(p["bases"], axis, {x["id"] for x in faces[1:-1]})
    recipes = _mixtures(p["mixtures"], regions)
    laws = _distinct([label(x) for x in elements(p["laws"])], p["laws"])
    _check(set(laws) <= {"arithmetic", "harmonic"}, "unknown effective response law", p["laws"])
    criterion = fields(props["criterion"], {"material", "components", "comparison"})
    selected = label(criterion["material"])
    counts = _pair(criterion["components"], lambda x: budget(x, maximum=len(regions)))
    _check(selected in materials and label(criterion["comparison"]) == "closed_overlap",
           "declare a constituent connectivity constraint and closed interval overlap", props["criterion"])
    probes = _probes(p["probes"], axis, extent, chart, source["event"])
    lo, hi = (number(x["admissible_coordinate_native"][0]) for x in (faces[0], faces[-1]))
    for probe in probes.values():
        a, b = map(number, probe["span_native"])
        _check(lo <= a <= b <= hi, "probe outside column", p["probes"])
        if probe["role"] == "fit" and layout["time"]["kind"] != "nominal":
            _check(layout["time"]["kind"] in {"point", "interval"} and layout["time"]["epoch"] == "unix"
                   and ExactInterval.read(layout["time"]).includes(number(probe["at_s"])),
                   "probe outside fit dataset time support", p["probes"])
    size = len(laws) * prod(len(b["choices"]) for b in bases.values()) * prod(map(len, recipes.values()))
    limit = budget(props["budget"], positive=True, maximum=256)
    _check(size <= limit and size * size * len(probes) <= 131072
           and size * len(probes) * len(regions) <= 32768,
           "the complete family and pair comparisons must fit the declared search budget", props["budget"])
    split = {"dataset": data["identity"], "original": source["original"], "probes": probes,
             "frame": scope["frame"], "clock": stamp, "unit": chart}
    return {"format": METHOD, "model": model["identity"], **split, "split_sha256": digest(split),
            "geometry": shape["identity"], "bases": bases, "recipes": recipes, "laws": laws,
            "materials_si": materials, "connected_material": selected, "component_bounds": list(counts),
            "candidates": size, "budget": limit}
