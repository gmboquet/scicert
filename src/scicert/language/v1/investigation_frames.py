"""Exact chart registration for axis-aligned Cartesian points and bounded cells."""
from __future__ import annotations

from datetime import datetime
from fractions import Fraction as Q
from math import prod
import re

from .compiler import digest
from .investigation_forms import insist
from .scientific_support import DATUM_PLACEHOLDERS
from .types import unit_info

AXES = {"east": (0, 1), "west": (0, -1), "north": (1, 1), "south": (1, -1),
        "up": (2, 1), "down": (2, -1)}
FULL = {"handedness", "vertical", "epoch", "first", "count", "precision"}


def literal_vector(kind, node):
    """Keep chart labels until the coordinate declaration is known."""
    def parse(term):
        negative = term.kind == "unary" and term["op"] == "-"
        value = term["operand"] if negative else term
        if kind == "indices":
            insist(value.kind == "number" and value["text"].isdigit() and int(value["text"]) < 2**31,
                   "INDEX", "indices must be bounded integers", term)
            return (-1 if negative else 1) * int(value["text"])
        insist(value.kind == "quantity", "FRAME", "supply a coordinate with its chart unit", term)
        magnitude = (-1 if negative else 1) * Q(value["text"])
        insist(max(magnitude.numerator.bit_length(), magnitude.denominator.bit_length()) <= 256,
               "LIMIT", "coordinate exceeds its arithmetic bound", term)
        return {"value": str(magnitude), "unit": value["unit"]}

    if kind == "distance":
        return parse(node)
    insist(node.kind == "array" and 1 <= len(node["items"]) <= 3, "FRAME",
           "give one entry per coordinate axis", node)
    return [parse(term) for term in node["items"]]


def _distance(value, chart, site, *, signed=False):
    insist(value["unit"] == chart["unit"], "UNIT", f"use chart unit {chart['unit']}", site)
    magnitude = Q(value["value"]) * Q(chart["metres_per_unit"])
    insist(signed or magnitude >= 0, "FRAME", "error bounds must be nonnegative", site)
    return magnitude


def _vector(values, chart, site):
    insist(len(values) == len(chart["axes"]), "FRAME", "coordinate rank differs from frame", site)
    return [_distance(v, chart, n, signed=True) for v, n in zip(values, site["items"], strict=True)]


def _chart(fields, args):
    axes = fields["axes"].split(",")
    insist(all(axis in AXES for axis in axes), "FRAME", "use named Cartesian compass or vertical axes", args["axes"])
    indices = [AXES[axis][0] for axis in axes]
    insist(len(set(indices)) == len(indices), "FRAME", "opposed axes do not span a frame", args["axes"])
    inversions = sum(a > b for j, a in enumerate(indices) for b in indices[j+1:])
    parity = (-1)**inversions * prod(AXES[axis][1] for axis in axes)
    hand = "right" if parity == 1 else "left"
    vertical = next((axis for axis in axes if AXES[axis][0] == 2), "none")
    datum = fields["datum"]
    insist(re.fullmatch(r"[A-Za-z0-9_][A-Za-z0-9_.:-]{0,127}", datum)
           and datum.casefold() not in DATUM_PLACEHOLDERS,
           "FRAME", "name one unambiguous registered datum", args["datum"])
    missing = FULL - fields.keys()
    chart = {"axes": axes, "datum": datum, "unit": fields["unit"],
             "metres_per_unit": str(unit_info(fields["unit"])[1]), "handedness": hand, "vertical": vertical}
    if missing:
        insist(missing == FULL and fields["unit"] == "m", "FRAME",
               "complete the frame with " + ", ".join(sorted(missing)), args["axes"])
        return {**chart, "complete": False}
    insist(fields["handedness"] == hand, "FRAME", "handedness conflicts with ordered axes", args["handedness"])
    insist(fields["vertical"] == vertical, "FRAME", "vertical sign conflicts with ordered axes", args["vertical"])
    epoch = fields["epoch"]
    try:
        parsed = datetime.strptime(epoch, "%Y-%m-%dT%H:%M:%SZ")
    except ValueError:
        parsed = None
    insist(parsed is not None and parsed.isoformat() + "Z" == epoch, "EPOCH",
           "supply a UTC reference epoch at whole seconds", args["epoch"])
    first, count = fields["first"], fields["count"]
    insist(len(first) == len(count) == len(axes) and min(count) > 0, "INDEX",
           "declare a nonempty index range on every axis", args["count"])
    precision = _distance(fields["precision"], chart, args["precision"])
    return {**chart, "epoch": epoch, "first": first, "count": count,
            "precision_m": str(precision), "complete": True}


def _frame(fields, args):
    chart = _chart(fields, args)
    return {"source_chart": chart, "target_chart": chart, "target": digest(chart),
            "order": list(range(len(chart["axes"]))), "sign": [1] * len(chart["axes"]),
            "offset_m": ["0"] * len(chart["axes"]), "shared_error_m": "0",
            "endpoint_error_m": chart.get("precision_m"), "parity": 1, "chain": []}


def _chart_of(rows, key, site):
    frame = rows[key]["spatial"]
    insist(frame["target_chart"]["complete"], "FRAME", "a coordinate operation needs a complete frame", site)
    return frame


def _transform(fields, args, rows):
    insist(fields["method"] == "signed_axes", "TRANSFORM",
           "only signed axis permutations and translations are admitted", args["method"])
    prior = _chart_of(rows, fields["frame"], args["frame"])
    dest = _chart_of(rows, fields["to"], args["to"])
    insist(not dest["chain"] and len(prior["chain"]) < 32, "TRANSFORM",
           "choose a direct target chart and at most 32 links", args["to"])
    left, right = prior["target_chart"], dest["target_chart"]
    insist(left["datum"] == right["datum"] and left["epoch"] == right["epoch"],
           "TRANSFORM", "datum or reference epoch change needs a registered operation", args["to"])
    source = [AXES[a] for a in left["axes"]]
    target = [AXES[a] for a in right["axes"]]
    axes = [i for i, _ in source]
    insist(set(axes) == {i for i, _ in target}, "TRANSFORM", "coordinate directions differ", args["to"])
    order = [axes.index(axis) for axis, _ in target]
    sign = [source[i][1] * t[1] for i, t in zip(order, target)]
    parity = 1 if left["handedness"] == right["handedness"] else -1
    insist(fields["parity"] == ("preserve" if parity == 1 else "reverse"), "TRANSFORM",
           "explicitly acknowledge the orientation of this transform", args["parity"])
    insist([left["count"][i] for i in order] == right["count"], "INDEX",
           "axis changes must preserve the cell counts", args["to"])
    shift = _vector(fields["shift"], right, args["shift"])
    error = _distance(fields["error"], right, args["error"])
    return {"source_chart": prior["source_chart"], "target_chart": right, "target": dest["target"],
            "order": [prior["order"][i] for i in order],
            "sign": [s * prior["sign"][i] for s, i in zip(sign, order)],
            "offset_m": [str(d + s * Q(prior["offset_m"][i])) for d, s, i in zip(shift, sign, order)],
            "shared_error_m": str(Q(prior["shared_error_m"]) + error),
            "endpoint_error_m": str(Q(prior["endpoint_error_m"]) + Q(right["precision_m"])),
            "parity": prior["parity"] * parity,
            "chain": [*prior["chain"], {"to": dest["target"], "order": order, "sign": sign,
                                        "parity": parity, "shift_m": list(map(str, shift)), "error_m": str(error)}]}


def _map(frame, point):
    return [Q(shift) + sign * point[i] for shift, sign, i in
            zip(frame["offset_m"], frame["sign"], frame["order"], strict=True)]


def _location(op, fields, args, rows):
    frame = _chart_of(rows, fields["frame"], args["frame"])
    raw, dest = frame["source_chart"], frame["target_chart"]
    endpoint = Q(frame["endpoint_error_m"]) + _distance(fields["error"], raw, args["error"])
    total = endpoint + Q(frame["shared_error_m"])
    result = {"target": frame["target"], "axes": dest["axes"], "datum": dest["datum"],
              "epoch": dest["epoch"], "error_m": str(total), "parity": frame["parity"]}
    if op == "position":
        coords = _map(frame, _vector(fields["coordinates"], raw, args["coordinates"]))
        return {**result, "point_m": list(map(str, coords)),
                "enclosure_m": [[str(x - total), str(x + total)] for x in coords]}
    index = fields["index"]
    insist(len(index) == len(raw["first"]), "INDEX", "index rank differs from chart", args["index"])
    ordinal = [i - first for i, first in zip(index, raw["first"])]
    insist(all(0 <= i < n for i, n in zip(ordinal, raw["count"])), "INDEX",
           "cell outside the declared half-open index domain", args["index"])
    target_index = [first + (ordinal[i] if sign == 1 else count - 1 - ordinal[i])
                    for first, count, sign, i in zip(dest["first"], dest["count"], frame["sign"], frame["order"])]
    lo = _vector(fields["lower"], raw, args["lower"])
    hi = _vector(fields["upper"], raw, args["upper"])
    widths = [b - a for a, b in zip(lo, hi)]
    insist(min(widths) > 2 * endpoint, "CELL", "uncertainty permits a collapsed or reversed cell", args["upper"])
    # One translation acts on both endpoints. It cancels in every width,
    # whereas each endpoint may have its own digitization and picking error.
    nominal = prod(widths)
    lower = prod(w - 2 * endpoint for w in widths)
    upper = prod(w + 2 * endpoint for w in widths)
    bounds = [[str(min(a, b) - total), str(max(a, b) + total)] for a, b in zip(_map(frame, lo), _map(frame, hi))]
    return {**result, "index": target_index, "enclosure_m": bounds,
            "measure": {"dimension": len(widths), "unit": "m^" + str(len(widths)),
                        "nominal": str(nominal), "lower": str(lower), "upper": str(upper),
                        "shared_translation_cancels": True}}


def lower_spatial(op, fields, args, rows, support):
    if op == "frame":
        spatial = _frame(fields, args)
    elif op == "transform":
        spatial = _transform(fields, args, rows)
    elif op in {"position", "cell"}:
        spatial = _location(op, fields, args, rows)
    elif op == "sensor" and "at" in fields:
        location = rows[fields["at"]]
        insist(location["spatial"]["target"] == support["frame"], "SUPPORT",
               "map the sensor to its reading's physical frame", args["at"])
        return {"target": support["frame"], "location": location["identity"],
                "enclosure_m": location["spatial"]["enclosure_m"], "alignment_established": False}
    else:
        return None
    support["frame"] = spatial["target"]
    return spatial
