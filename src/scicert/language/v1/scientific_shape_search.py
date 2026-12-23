"""Exact finite comparisons for competing material histories and future probes."""

from bisect import bisect_right
from fractions import Fraction as Q
from itertools import combinations, product

from scicert.core.budget import Budget
from scicert.core.codec import raw_digest
from scicert.core.errors import VerificationError, require

from .compiler import canonical, decode_json, digest, validate_compilation
from .exact_wire import format_rational as wire, parse_rational as number
from .scientific_access import scientific_asset_reader
from .scientific_archive import _CUSTODY, _CUSTODY_OPEN


def _measurements(plan, raw):
    require(type(raw) is bytes and raw_digest(raw) == plan["original"], "SHAPE_ORIGINAL")
    obj = decode_json(raw)
    expected = {key: probe for key, probe in plan["probes"].items() if probe["role"] == "fit"}
    vertical = next(a for a in plan["frame"]["axes"] if a["basis"] == 2)
    require(type(obj) is dict and obj.keys() == {"format", "frame", "axis", "clock", "unit", "rows"}
            and obj["format"] == "scicert-column-readings/1" and obj["frame"] == plan["frame"]["id"]
            and obj["axis"] == [vertical["id"], vertical["unit"]["expression"], vertical["direction"]]
            and obj["clock"] == ["utc", "unix"] and obj["unit"] == plan["unit"]["expression"]
            and type(obj["rows"]) is list and len(obj["rows"]) == len(expected)
            and canonical(obj) == raw, "SHAPE_READINGS")
    scale = number(plan["unit"]["scale"])
    measured = {}
    for key, row in zip(sorted(expected), obj["rows"], strict=True):
        probe = expected[key]
        require(type(row) is list and len(row) == 6
                and row[:4] == [key, probe["at_s"], *probe["span_native"]], "SHAPE_SUPPORT")
        lo, hi = (number(x) * scale for x in row[4:])
        require(lo <= hi, "SHAPE_BAND")
        measured[key] = lo, hi
    return measured


def _components(order, mixture, material):
    """Components of the support of a constituent on a face-adjacency graph."""
    runs = []
    joined = False
    for region in order:
        if number(mixture[region].get(material, "0/1")) > 0:
            if not joined:
                runs.append([])
            runs[-1].append(region)
            joined = True
        else:
            joined = False
    return runs


def _boundaries(plan, geometry, coefficients, regions, work):
    endpoints = []
    for face in geometry["interfaces"]:
        key = face["id"]
        lo, hi = map(number, face["admissible_coordinate_native"])
        center = (lo + hi) / 2
        positions = []
        for end in (0, 1):
            value = center
            for mode, coefficient in coefficients.items():
                moves = plan["bases"][mode]["moves"]
                if key in moves:
                    value = work.fraction(value + number(coefficient) * number(moves[key][end]))
            if not lo <= value <= hi:
                return None, ["CONTACT_BAND", key, end]
            positions.append(value)
        endpoints.append(positions)
    for i, name in enumerate(regions):
        minimum = number(geometry["regions"][name]["minimum_thickness_native"])
        for end in (0, 1):
            if endpoints[i+1][end] - endpoints[i][end] < minimum:
                return None, ["LAYER_ORDER", name, end]
    return endpoints, None


def _responses(plan, geometry, mixture, law, work):
    result = {}
    for region, parts in mixture.items():
        total, response = Q(0), Q(0)
        for key, quantity in parts.items():
            part = number(quantity)
            lo, hi = map(number, geometry["regions"][region]["composition"][key]["admissible_fraction"])
            if not lo <= part <= hi:
                return None, ["FRACTION_BAND", region, key]
            value = number(plan["materials_si"][key])
            total = work.fraction(total + part)
            response = work.fraction(response + (part * value if law == "arithmetic" else part / value))
        if total != 1:
            return None, ["SIMPLEX", region, wire(total)]
        result[region] = response if law == "arithmetic" else work.fraction(1 / response)
    return result, None


def _predict(plan, probe, endpoints, regions, responses, work):
    start, end = map(number, plan["clock"]["seconds"])
    weight = (number(probe["at_s"]) - start) / (end - start)
    faces = [work.fraction(a + (b-a)*weight) for a, b in endpoints]
    left, right = map(number, probe["span_native"])
    if left == right:
        # Larger native coordinate owns an interior face. The last layer owns the far exterior.
        name = regions[min(len(regions)-1, bisect_right(faces, left)-1)]
        portions = {name: Q(1)}
    else:
        portions = {}
        for i, name in enumerate(regions):
            width = min(right, faces[i+1]) - max(left, faces[i])
            if width > 0:
                portions[name] = work.fraction(width / (right-left))
    require(sum(portions.values()) == 1, "SHAPE_PARTITION")
    value = Q(0)
    for key, fraction in portions.items():
        value = work.fraction(value + fraction * responses[key])
    radius = number(probe["radius_si"])
    return {"value_si": wire(value), "band_si": [wire(value-radius), wire(value+radius)],
            "membership": {k: wire(v) for k, v in portions.items()}}


def _gap(left, right):
    a, b = map(number, left["band_si"])
    c, d = map(number, right["band_si"])
    return max(a-d, c-b)


def _pair(left, right, probes):
    gaps = {k: _gap(left["predictions"][k], right["predictions"][k])
            for k, p in probes.items() if p["role"] == "prospective"}
    ordered = sorted(gaps, key=lambda k: (-gaps[k], k))
    return {"alternatives": [left["identity"], right["identity"]],
            "topology_changed": left["topology_sha256"] != right["topology_sha256"],
            "clearance_si": {k: wire(gaps[k]) for k in ordered},
            "separating_probes": [k for k in ordered if gaps[k] > 0]}


def _search(plan, geometry, raw):
    work = Budget()
    require(plan["geometry"] == geometry["identity"], "SHAPE_GEOMETRY")
    measured = _measurements(plan, raw)
    by_face = {entry["faces"][0]: key for key, entry in geometry["regions"].items()}
    order = [by_face[x["id"]] for x in geometry["interfaces"][:-1]]
    bases = sorted(plan["bases"])
    axes = [plan["bases"][key]["choices"] for key in bases]
    axes.extend(plan["recipes"][name] for name in order)
    lower, upper = plan["component_bounds"]
    options, excluded = [], []
    plan_hash = digest(plan)
    for *values, law in product(*axes, plan["laws"]):
        work.tick()
        coefficients = dict(zip(bases, values[:len(bases)], strict=True))
        mixture = dict(zip(order, values[len(bases):], strict=True))
        selection = {"coefficients": coefficients, "mixture": mixture, "law": law}
        uid = digest({"plan": plan_hash, "selection": selection})
        candidate = {"identity": uid, **selection}
        endpoints, reason = _boundaries(plan, geometry, coefficients, order, work)
        if reason is None:
            response, reason = _responses(plan, geometry, mixture, law, work)
        if reason is not None:
            excluded.append({**candidate, "reason": reason})
            continue
        runs = {key: _components(order, mixture, key) for key in plan["materials_si"]}
        count = len(runs[plan["connected_material"]])
        if not lower <= count <= upper:
            excluded.append({**candidate, "reason": ["COMPONENT_COUNT", count]})
            continue
        predictions = {key: _predict(plan, probe, endpoints, order, response, work)
                       for key, probe in plan["probes"].items()}
        failures = {}
        for key, (lo, hi) in measured.items():
            a, b = map(number, predictions[key]["band_si"])
            if a > hi or b < lo:
                failures[key] = wire(max(a-hi, lo-b))
        topology = digest({"order": order, "components": runs})
        motion = [list(map(wire, pair)) for pair in endpoints]
        state = digest({"selection": uid, "split": plan["split_sha256"], "topology": topology,
                        "motion": motion, "predictions": predictions})
        record = {**candidate, "components": runs, "endpoints_native": motion,
                  "topology_sha256": topology, "prediction_key": state, "predictions": predictions}
        if failures:
            excluded.append({**record, "reason": ["FIT_DISJOINT", failures]})
        else:
            options.append(record)
    require(len(options) + len(excluded) == plan["candidates"], "SHAPE_ENUMERATION")
    pairs = [_pair(a, b, plan["probes"]) for a, b in combinations(options, 2)]
    status = ("NO_COMPATIBLE_MEMBER" if not options else
              "SINGLE_GRID_MEMBER" if len(options) == 1 else "MULTIPLE_COMPATIBLE_MEMBERS")
    return {"status": status, "feasible": options, "excluded": excluded, "comparisons": pairs,
            "fit_si": {k: list(map(wire, band)) for k, band in measured.items()}}


def execute_shape(source, artifact, *, custody=None, dependencies=()):
    compiled = validate_compilation(source, artifact, dependencies)
    graph = compiled["scientific"]
    nodes = {row["identity"]: row for row in graph["nodes"]}
    experiment, = (r["producer"] for r in nodes[graph["study"]]["reference_sites"] if r["field"] == "prediction")
    selected = nodes[experiment]["experiment"].get("shape_inference")
    require(selected in nodes and "shape" in nodes[selected], "SHAPE_NOT_DECLARED")
    plan = nodes[selected]["shape"]
    record = {"format": "scicert-column-competition/1", "compilation": compiled["identity"],
              "experiment": experiment, "inference": selected, "plan": plan,
              "field_structure_identified": False, "transport_verified": False}

    def receipt(details):
        report = {**record, **details}
        return {**report, "receipt_sha256": digest(report)}

    if custody is None:
        return receipt({"status": "OPEN_CUSTODY"})
    require(type(custody) is dict and custody.keys() == _CUSTODY, "SHAPE_CUSTODY")
    try:
        read = scientific_asset_reader(source, compiled, dependencies=dependencies,
                                       phase="predict", root=experiment, **custody)
        raw, evidence = read(plan["dataset"])
    except VerificationError as exc:
        if exc.code not in _CUSTODY_OPEN:
            raise
        return receipt({"status": "OPEN_INPUT_AVAILABILITY", "reason": exc.code})
    geometry = nodes[plan["model"]]["model"]["geometry"]
    result = _search(plan, geometry, raw)
    return receipt({**result, "input": {key: evidence[key] for key in (
        "selection", "original", "node", "access_head", "phase", "forecast_readiness")}})
