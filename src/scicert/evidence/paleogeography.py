"""Conditional spherical plate reconstructions of two in-situ depositional localities.

Each admissible chronology/frame pair has one deposition parameter for both sites.
On a rotation stage the normalized linear interpolation of two unit quaternions
acts by a quadratic-over-quadratic rational rotation. The projected difference
is bounded on that same parameter interval using homogeneous Bernstein coefficients.
"""
from bisect import bisect_right
from collections.abc import Mapping
from fractions import Fraction
from math import comb

from scicert.core.codec import decode, raw_digest
from scicert.core.errors import require
from scicert.numerics.rational import format_q
from . import chronology_proxy as proxy
from . import joint_chronology as dates

REQUEST = "scicert-paleogeographic-separation/1"
FRAMES = "scicert-spherical-plate-trajectories/1"
ENCLOSED_FRAMES = "scicert-spherical-plate-trajectory-enclosures/1"
CHORD_ENCLOSURES = "scicert-spherical-trajectory-chord-enclosures/1"
SITE = "scicert-in-situ-fossil-location/1"
DATUM = "scicert-spherical-reference-datum/1"
RESULT = "scicert-paleogeographic-separation-result/1"
_MAX_REFINEMENT_DEPTH = 16


def _fields(value, keys):
    require(type(value) is dict and set(value) == set(keys), "PALEOGEOGRAPHY_FIELDS")


def _dot(a, b):
    return sum(x * y for x, y in zip(a, b, strict=True))


def _unit(value, n):
    require(type(value) is list and len(value) == n, "PALEOGEOGRAPHY_UNIT_VECTOR")
    v = tuple(map(dates._number, value))
    require(_dot(v, v) == 1, "PALEOGEOGRAPHY_UNIT_VECTOR")
    return v


def _frames(doc, original):
    _fields(doc, ("format", "model", "base_frame", "anchor_frame", "reference_datum", "radius_m", "age_axis", "alternatives"))
    require(doc["format"] == FRAMES and doc["model"] == "rigid-sphere-normalized-linear-quaternion/v1", "PALEOGEOGRAPHY_FRAMES")
    dates._id(doc["base_frame"])
    dates._id(doc["anchor_frame"])
    radius = dates._number(doc["radius_m"])
    require(radius > 0, "PALEOGEOGRAPHY_RADIUS")
    datum = decode(original(doc["reference_datum"]), dates.LIMITS)
    _fields(datum, ("format", "id", "radius_m", "reference_epoch", "axes", "orientation_source"))
    dates._id(datum["id"])
    require(datum["format"] == DATUM and dates._number(datum["radius_m"]) == radius
            and datum["reference_epoch"] == "1950-CE"
            and datum["axes"] == ["equator-prime-meridian", "equator-90-degrees-east", "north-pole"],
            "PALEOGEOGRAPHY_DATUM")
    original(datum["orientation_source"])
    epoch, scale = dates._axis(doc["age_axis"])
    alternatives = {}
    for alternative in dates._rows(doc["alternatives"], 16):
        _fields(alternative, ("id", "plates"))
        name = dates._id(alternative["id"])
        require(name not in alternatives and type(alternative["plates"]) is dict and 0 < len(alternative["plates"]) <= 64,
                "PALEOGEOGRAPHY_FRAME_ALTERNATIVE")
        plates = {}
        for plate, knots in alternative["plates"].items():
            dates._id(plate)
            ages, rotations = [], []
            for node in dates._rows(knots, 64, 2):
                _fields(node, ("age", "quaternion_wxyz"))
                age = epoch + scale * dates._number(node["age"])
                q = _unit(node["quaternion_wxyz"], 4)
                if ages:
                    require(age > ages[-1] and _dot(q, rotations[-1]) > 0, "PALEOGEOGRAPHY_ROTATION_STAGE")
                else:
                    require(age == 0 and q == (1, 0, 0, 0), "PALEOGEOGRAPHY_REFERENCE_EPOCH")
                ages.append(age)
                rotations.append(q)
            plates[plate] = (ages, rotations)
        alternatives[name] = plates
    return radius, alternatives


def _site(doc, frames, events, radius):
    _fields(doc, ("format", "specimen", "association", "horizon", "plate", "base_frame", "reference_datum", "unit_position_xyz", "position_chord_error_m"))
    require(doc["format"] == SITE and doc["association"] == "in-situ-at-deposition" and doc["base_frame"] == frames["base_frame"],
            "PALEOGEOGRAPHY_DEPOSITION_SITE")
    require(doc["reference_datum"] == frames["reference_datum"], "PALEOGEOGRAPHY_DATUM")
    dates._id(doc["specimen"])
    dates._id(doc["plate"])
    loc = dates._location(doc["horizon"])
    require(events.get(loc["id"]) == loc, "PALEOGEOGRAPHY_HORIZON_BINDING")
    error = dates._number(doc["position_chord_error_m"])
    require(0 <= error <= 2 * radius, "PALEOGEOGRAPHY_LOCATION_ERROR")
    return loc, _unit(doc["unit_position_xyz"], 3), error


def _chord_enclosures(doc, frame_source, alternatives, site_sources, sites, radius):
    """Bind uniform chord bounds to both exact sites and every nominal stage."""
    _fields(doc, ("format", "nominal_frames", "alternatives"))
    require(doc["format"] == CHORD_ENCLOSURES and doc["nominal_frames"] == frame_source,
            "PALEOGEOGRAPHY_CHORD_ENCLOSURE_SOURCE")
    bounds = doc["alternatives"]
    require(type(bounds) is dict and bounds.keys() == alternatives.keys(),
            "PALEOGEOGRAPHY_CHORD_ENCLOSURE_SCOPE")
    result = {}
    for name, plates in alternatives.items():
        by_site = bounds[name]
        require(type(by_site) is dict and set(by_site) == set(site_sources),
                "PALEOGEOGRAPHY_CHORD_ENCLOSURE_SCOPE")
        site_bounds = []
        for source, site in zip(site_sources, sites, strict=True):
            require(site["plate"] in plates, "PALEOGEOGRAPHY_PLATE")
            knots, _ = plates[site["plate"]]
            stage_bounds = by_site[source]
            require(type(stage_bounds) is list and len(stage_bounds) == len(knots) - 1,
                    "PALEOGEOGRAPHY_CHORD_ENCLOSURE_STAGES")
            chord = tuple(map(dates._number, stage_bounds))
            require(all(0 <= bound <= 2 * radius for bound in chord),
                    "PALEOGEOGRAPHY_CHORD_ENCLOSURE_BOUND")
            site_bounds.append(chord)
        result[name] = site_bounds
    return result


def _stage(path, age):
    ages, rotations = path
    require(ages[0] <= age <= ages[-1], "PALEOGEOGRAPHY_FRAME_COVERAGE")
    i = min(bisect_right(ages, age) - 1, len(ages) - 2)
    t = (age - ages[i]) / (ages[i + 1] - ages[i])
    return tuple(a + (b - a) * t for a, b in zip(rotations[i], rotations[i + 1], strict=True))


def _projection(q, site, axis):
    """Numerator of axis . (q * site * conjugate(q)), with q in scalar-first order."""
    w, x, y, z = q
    v = (x, y, z)
    px, py, pz = site
    cross = (y*pz-z*py, z*px-x*pz, x*py-y*px)
    return (w*w - _dot(v, v))*_dot(axis, site) + 2*_dot(axis, v)*_dot(v, site) + 2*w*_dot(axis, cross)


def _coefficients(path, ages, site, axis, lo, hi):
    a = _stage(path, dates._at_y(ages, lo))
    b = _stage(path, dates._at_y(ages, hi))
    n0, n2 = _projection(a, site, axis), _projection(b, site, axis)
    n1 = (_projection(tuple(x+y for x,y in zip(a,b)), site, axis) - n0 - n2) / 2
    return (n0, n1, n2), (_dot(a, a), _dot(a, b), _dot(b, b))


def _product(a, b):
    """Bernstein coefficients of the product of two degree-two polynomials."""
    return [sum(Fraction(comb(2, i)*comb(2, k-i), comb(4, k))*a[i]*b[k-i]
                for i in range(max(0, k-2), min(2, k)+1)) for k in range(5)]


def _bounds(paths, ages, sites, axis, radius, lo, hi):
    left, right = [_coefficients(path, age, site, axis, lo, hi) for path, age, site in zip(paths, ages, sites, strict=True)]
    denominator = _product(left[1], right[1])
    # Every weight is positive on a short rotation stage. The rational curve
    # is a convex combination of these five signed-separation coefficients.
    require(min(denominator) > 0, "PALEOGEOGRAPHY_ROTATION_STAGE")
    controls = [radius * (a-b)/d for a,b,d in zip(_product(left[0],right[1]), _product(right[0],left[1]), denominator, strict=True)]
    return min(controls), max(controls), controls[0], controls[-1]


def _cell(cell, paths, ages, sites, axis, radius, error, tolerance, budget, chord_enclosures=None):
    vertices = [tuple(map(Fraction, point)) for point in cell["vertices"]]
    a, b = min(vertices, key=lambda p: p[1]), max(vertices, key=lambda p: p[1])
    lo, hi = a[1], b[1]
    cuts = {lo, hi}
    trajectory_error = 0
    for index, ((knots, _), (origin, slope)) in enumerate(zip(paths, ages, strict=True)):
        start, end = sorted((origin + slope * lo, origin + slope * hi))
        require(knots[0] <= start <= end <= knots[-1], "PALEOGEOGRAPHY_FRAME_COVERAGE")
        if slope:
            cuts.update((k-origin)/slope for k in knots if start < k < end)
        if chord_enclosures is not None:
            trajectory_error += max(
                bound for left, right, bound in zip(knots[:-1], knots[1:], chord_enclosures[index], strict=True)
                if left <= end and start <= right
            )
    ordered = sorted(cuts)
    pending = [(u,v,0) for u,v in zip(ordered,ordered[1:])] or [(lo,hi,0)]
    lower, upper, witnesses = None, None, []
    while pending:
        u, v, depth = pending.pop()
        budget[0] += 1
        require(budget[0] <= dates._MAX_CLIPS, "RESOURCE_LIMIT")
        l, h, f, g = _bounds(paths, ages, sites, axis, radius, u, v)
        if max(min(f,g)-l, h-max(f,g)) > tolerance and depth < _MAX_REFINEMENT_DEPTH:
            mid = (u+v)/2
            pending.extend(((u,mid,depth+1),(mid,v,depth+1)))
            continue
        witnesses.extend(((f,u),(g,v)))
        lower = l if lower is None else min(l,lower)
        upper = h if upper is None else max(h,upper)

    def witness(pair):
        value, y = pair
        x = a[0] if lo == hi else a[0] + (b[0]-a[0])*(y-lo)/(hi-lo)
        return {"projected_separation_m": format_q(value), "chronology_parameters": dates._wire((x,y)),
                "site_deposition_ages_bp_years": [format_q(dates._at_y(age,y)) for age in ages]}

    minimum, maximum = min(witnesses), max(witnesses)
    excess = max(minimum[0]-lower, upper-maximum[0])
    total_error = error + trajectory_error
    return {"calibration_cell": cell["calibration_cell"], "shared_parameter_range": dates._wire((lo,hi)),
            "nominal_projection_enclosure_m": dates._wire((lower,upper)),
            "projection_enclosure_m": dates._wire((max(-2*radius,lower-total_error), min(2*radius,upper+total_error))),
            **({"trajectory_chord_error_m": format_q(trajectory_error)} if chord_enclosures is not None else {}),
            "attained_low": witness(minimum), "attained_high": witness(maximum),
            "nominal_extremum_error_bound_m": format_q(excess), "requested_numerical_precision_met": excess <= tolerance}


def evaluate(request, *, adopted_digest, attachments):
    require(type(request) is bytes and raw_digest(request) == adopted_digest and isinstance(attachments, Mapping), "PALEOGEOGRAPHY_REQUEST_PIN")
    q = decode(request, dates.LIMITS)
    _fields(q, ("format", "chronology", "frames", "left_site", "right_site", "target", "frames_by_history"))
    require(q["format"] == REQUEST, "PALEOGEOGRAPHY_REQUEST")
    used = set()

    def original(key):
        proxy._digest_ref(key)
        raw = attachments.get(key)
        require(type(raw) is bytes and len(raw) <= dates.LIMITS.bytes and raw_digest(raw) == key, "PALEOGEOGRAPHY_ORIGINAL")
        used.add(key)
        return raw

    chronology, sections, events = proxy._chronology(original, original(q["chronology"]))
    frames = decode(original(q["frames"]), dates.LIMITS)
    enclosure_source = None
    if type(frames) is dict and frames.get("format") == ENCLOSED_FRAMES:
        _fields(frames, ("format", "nominal_frames", "chord_enclosures"))
        frame_source, enclosure_source = frames["nominal_frames"], frames["chord_enclosures"]
        proxy._digest_ref(enclosure_source)
        require(enclosure_source not in (frame_source, q["frames"]), "PALEOGEOGRAPHY_CHORD_ENCLOSURE_SOURCE")
        frames = decode(original(frame_source), dates.LIMITS)
    radius, alternatives = _frames(frames, original)
    target = q["target"]
    _fields(target, ("name", "anchor_frame", "reference_datum", "projection_axis_xyz", "maximum_absolute_error_m"))
    dates._id(target["name"])
    require(target["anchor_frame"] == frames["anchor_frame"], "PALEOGEOGRAPHY_TARGET_FRAME")
    require(target["reference_datum"] == frames["reference_datum"], "PALEOGEOGRAPHY_DATUM")
    axis = _unit(target["projection_axis_xyz"], 3)
    tolerance = dates._number(target["maximum_absolute_error_m"])
    require(tolerance >= 0, "PALEOGEOGRAPHY_TOLERANCE")
    site_sources = [q[k] for k in ("left_site", "right_site")]
    raw_sites = [decode(original(source), dates.LIMITS) for source in site_sources]
    sites = [_site(s,frames,events,radius) for s in raw_sites]
    require(raw_sites[0]["specimen"] != raw_sites[1]["specimen"], "PALEOGEOGRAPHY_SPECIMEN")
    chord_enclosures = None
    if enclosure_source is not None:
        chord_enclosures = _chord_enclosures(decode(original(enclosure_source), dates.LIMITS),
                                             frame_source, alternatives, site_sources, raw_sites, radius)
    pairing = q["frames_by_history"]
    require(type(pairing) is dict and set(pairing) == set(sections), "PALEOGEOGRAPHY_PAIRING")
    declared = set()
    for names in pairing.values():
        require(type(names) is list and names and all(type(n) is str and n in alternatives for n in names)
                and len(set(names)) == len(names), "PALEOGEOGRAPHY_PAIRING")
        declared.update(names)
    require(declared == set(alternatives), "PALEOGEOGRAPHY_PAIRING")
    enclosures, scenarios, visited = [], [], [0]
    for history, names in sorted(pairing.items()):
        ages = [dates._age(s[0], sections[history]) for s in sites]
        for name in sorted(names):
            plates = alternatives[name]
            require(all(s["plate"] in plates for s in raw_sites), "PALEOGEOGRAPHY_PLATE")
            paths = [plates[s["plate"]] for s in raw_sites]
            bounds = None if chord_enclosures is None else chord_enclosures[name]
            cells = [_cell(c, paths, ages, [s[1] for s in sites], axis, radius, sum(s[2] for s in sites), tolerance, visited, bounds)
                     for c in chronology["histories"][history]["fit_support"]]
            pieces = [tuple(map(Fraction, c["projection_enclosure_m"])) for c in cells]
            enclosures.extend(pieces)
            scenarios.append({"chronology": history, "frame": name, "projection_enclosures_m": dates._merge(pieces), "cells": cells,
                              "joint_heldout_compatible": chronology["histories"][history]["joint_heldout_compatible"]})
    intervals = dates._merge(enclosures)
    if not intervals:
        orientation = "NO_COMPATIBLE_CHRONOLOGY"
    elif intervals == [["0/1", "0/1"]]:
        orientation = "PROJECTIONS_EQUAL"
    elif min(lo for lo,hi in enclosures) > 0:
        orientation = "LEFT_POSITIVE"
    elif max(hi for lo,hi in enclosures) < 0:
        orientation = "LEFT_NEGATIVE"
    else:
        orientation = "STRICT_ORDER_UNRESOLVED"
    precise = bool(intervals) and all(c["requested_numerical_precision_met"] for s in scenarios for c in s["cells"])
    status = chronology["resolution"]
    if status == "CONDITIONAL_SUPPORT" and not precise:
        status = "NUMERICAL_PRECISION_UNRESOLVED"
    return {"format": RESULT, "status": status, "request": adopted_digest, "originals": sorted(used), "target": target,
            "site_order": [s["specimen"] for s in raw_sites], "axis": "calendar-year-BP1950",
            "conditioning": "fitted-date-controls-and-declared-joint-frame-alternatives",
            "metric": "left-minus-right-anchored-chord-projection-at-respective-deposition-times",
            "chronology_resolution": chronology["resolution"], "shared_parameters": chronology["parameter_order"],
            "scenarios": scenarios, "projection_enclosures_m": intervals, "orientation": orientation,
            "requested_numerical_precision_met": precise, "maximum_refinement_depth": _MAX_REFINEMENT_DEPTH,
            "position_error_semantics": "outer-chord-error-radius-for-each-site; no-independence-assumed",
            **({"trajectory_enclosure": {"source": enclosure_source, "nominal_frames": frame_source,
                 "semantics": "uniform-stagewise-chord-bound-over-declared-site-support; no-independence-assumed"}}
               if chord_enclosures is not None else {}),
            "physical_trajectory_established": False, "fossil_biological_age_established": False,
            "posterior_probability_established": False, "empirical_confirmation_established": False}


def evaluate_source(source, store, request):
    require(type(request) is bytes, "SCIENTIFIC_INDEPENDENT_REQUEST_REQUIRED")
    q = decode(request, dates.LIMITS)
    require(type(q) is dict and type(q.get("target")) is dict and
            all(q.get(k) == source[k+"_digest"] for k in ("chronology","frames","left_site","right_site"))
            and q["target"].get("name") == source["target"] and q["target"].get("maximum_absolute_error_m") == source["maximum_absolute_error"],
            "SCIENTIFIC_PALEOGEOGRAPHY_TARGET")
    return evaluate(request, adopted_digest=raw_digest(request), attachments=store)
