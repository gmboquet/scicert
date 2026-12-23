"""Exact joint support for alternative two-parameter, piecewise-affine chronologies.

x is one calibration displacement shared by every dated control. y is one
deposition parameter shared by all sections in each alternative history. Knot
ages are affine in y. A control interpolates its registered offset curve at x.
In each curve cell every constraint is a closed rational half-plane. Clipping
the parameter rectangle therefore retains the complete feasible polygon,
including lines and points. A linear age contrast attains its extrema on its
vertices. No density, independence assumption or sampling coverage is inferred.
"""
from collections.abc import Mapping
from fractions import Fraction
import re

from scicert.core.budget import Limits
from scicert.core.codec import decode, raw_digest
from scicert.core.errors import require
from scicert.numerics.rational import format_q, rational


REQUEST = "scicert-joint-chronology-request/1"
MODEL = "scicert-joint-age-depth-histories/1"
CALIBRATION = "scicert-shared-calibration-curve/1"
CONTROL = "scicert-joint-dated-control/1"
RESULT = "scicert-joint-chronology-result/1"
LIMITS = Limits(bytes=1_048_576, depth=16, nodes=100_000, string_chars=512)
_ROLES = {"fit", "withheld", "tuned"}
# One call works on a finite explicit support family. These limits bound
# exact intersection work, including repeated checks for withheld intervals.
_MAX_CLIPS = 32_768


def _fields(doc, names):
    require(type(doc) is dict and set(doc) == set(names), "JOINT_CHRONOLOGY_FIELDS")


def _number(value):
    return rational(value, 96)


def _id(x):
    require(type(x) is str and re.fullmatch(r"[A-Za-z0-9][A-Za-z0-9_.:/-]{0,127}", x), "JOINT_CHRONOLOGY_ID")
    return x


def _rows(seq, limit, minimum=1):
    require(type(seq) is list and minimum <= len(seq), "JOINT_CHRONOLOGY_ROWS")
    require(len(seq) <= limit, "RESOURCE_LIMIT")
    return seq


def _interval(pair):
    require(type(pair) is list and len(pair) == 2, "JOINT_CHRONOLOGY_INTERVAL")
    lo, hi = map(_number, pair)
    require(lo <= hi, "JOINT_CHRONOLOGY_INTERVAL")
    return lo, hi


def _wire(pair):
    return [format_q(v) for v in pair]


def _axis(name):
    """Return (intercept, slope) mapping a calendar coordinate to years before 1950 CE.

    BP charts increase into the past. Astronomical CE years increase into the
    future and include year zero. Only absolute ages use the intercept. Model
    age slopes use the slope alone; calibration offsets remain in BP years.
    """
    scales = {"calendar-year-BP1950": (0, 1), "calendar-kyr-BP1950": (0, 1000),
              "calendar-Myr-BP1950": (0, 1_000_000), "year-CE": (1950, -1)}
    require(type(name) is str and name in scales, "JOINT_CHRONOLOGY_AXIS")
    return scales[name]


def _curve(raw):
    _fields(raw, ("format","axis","calibration_parameter","knots","groups"))
    require(raw["format"] == CALIBRATION and raw["axis"] == "calendar-year-BP1950", "JOINT_CHRONOLOGY_CALIBRATION")
    _id(raw["calibration_parameter"])
    knots = list(map(_number, _rows(raw["knots"], 32, 2)))
    require(all(b > a for a,b in zip(knots, knots[1:])), "JOINT_CHRONOLOGY_CALIBRATION_KNOTS")
    groups = raw["groups"]
    require(type(groups) is dict and 1 <= len(groups) <= 32, "JOINT_CHRONOLOGY_CALIBRATION")
    parsed = {}
    for g, offsets in groups.items():
        _id(g)
        require(type(offsets) is list and len(offsets) == len(knots), "JOINT_CHRONOLOGY_CALIBRATION_KNOTS")
        parsed[g] = list(map(_number, offsets))
    return knots, parsed


def _model(raw):
    _fields(raw, ("format","time_axis","depth_axis","deposition_parameter","parameter_range","histories"))
    require(raw["format"] == MODEL and raw["depth_axis"] == "metre-positive-down", "JOINT_CHRONOLOGY_MODEL")
    _id(raw["deposition_parameter"])
    epoch, scale = _axis(raw["time_axis"])
    yrange = _interval(raw["parameter_range"])
    histories = {}
    for history in _rows(raw["histories"], 16):
        _fields(history, ("id","sections"))
        name = _id(history["id"])
        sections = history["sections"]
        require(name not in histories and type(sections) is dict and 1 <= len(sections) <= 32, "JOINT_CHRONOLOGY_HISTORY")
        parsed = {}
        for section, segments in sections.items():
            _id(section)
            profile = []
            for segment in _rows(segments, 64):
                _fields(segment, ("depth","start_age","end_age","contact"))
                d0,d1 = _interval(segment["depth"])
                require(d1 > d0, "JOINT_CHRONOLOGY_DEPTH")
                ages = []
                for k in ("start_age","end_age"):
                    pair = segment[k]
                    require(type(pair) is list and len(pair) == 2, "JOINT_CHRONOLOGY_AFFINE_AGE")
                    ages.append((epoch+scale*_number(pair[0]),scale*_number(pair[1])))
                start,end = ages
                require(all(_at_y(end,y) >= _at_y(start,y) for y in yrange), "JOINT_CHRONOLOGY_AGE_REVERSAL")
                contact = segment["contact"]
                if not profile:
                    require(contact == "top", "JOINT_CHRONOLOGY_CONTACT")
                else:
                    prev = profile[-1]
                    require(prev[1] == d0, "JOINT_CHRONOLOGY_GEOMETRY")
                    if contact == "continuous":
                        require(start == prev[3], "JOINT_CHRONOLOGY_HIDDEN_HIATUS")
                    else:
                        require(contact == "hiatus" and all(_at_y(start,y) > _at_y(prev[3],y) for y in yrange),
                                "JOINT_CHRONOLOGY_CONTACT")
                profile.append((d0,d1,start,end,contact))
            parsed[section] = profile
        histories[name] = parsed
    return yrange, histories


def _at_y(affine, y):
    return affine[0]+affine[1]*y


def _location(raw):
    _fields(raw, ("id","section","depth","side","family"))
    require(raw["side"] in ("unique","shallower","deeper"), "JOINT_CHRONOLOGY_SIDE")
    return {"id": _id(raw["id"]), "section": _id(raw["section"]), "depth": _number(raw["depth"]),
            "side": raw["side"], "family": _id(raw["family"])}


def _age(location, sections):
    profile = sections.get(location["section"])
    require(profile is not None, "JOINT_CHRONOLOGY_SECTION")
    depth, side = location["depth"], location["side"]
    at_depth = [s for s in profile if s[0] <= depth <= s[1]]
    require(bool(at_depth), "JOINT_CHRONOLOGY_DEPTH_OUTSIDE_SECTION")
    if len(at_depth) == 2 and at_depth[-1][4] == "hiatus":
        require(side in ("shallower","deeper"), "JOINT_CHRONOLOGY_AMBIGUOUS_HIATUS")
    # Explicit one-sided limits can also be used in an alternative history
    # without a hiatus. At an endpoint there must actually be sediment on that side.
    if side == "shallower":
        at_depth = [s for s in at_depth if s[0] < depth]
    elif side == "deeper":
        at_depth = [s for s in at_depth if s[1] > depth]
    require(at_depth, "JOINT_CHRONOLOGY_SIDE")
    d0,d1,start,end,_ = at_depth[0]
    t = (depth-d0)/(d1-d0)
    return tuple(a+t*(b-a) for a,b in zip(start,end))


def _clip(poly, plane):
    """Clip an ordered convex polygon by a*x+b*y+c >= 0."""
    if not poly:
        return []
    a,b,c = plane
    out = []
    prev = poly[-1]
    v0 = a*prev[0]+b*prev[1]+c
    for curr in poly:
        v1 = a*curr[0]+b*curr[1]+c
        if (v0 < 0 < v1) or (v1 < 0 < v0):
            t = v0/(v0-v1)
            out.append(tuple(u+t*(v-u) for u,v in zip(prev,curr)))
        if v1 >= 0:
            out.append(curr)
        prev,v0 = curr,v1
    return list(dict.fromkeys(out))


def _band_rows(age, offset, observed):
    # calendar age at the dated depth equals observed calendar-equivalent age
    # plus the shared group correction. Each row is a*x + b*y <= upper.
    a,b = age
    c,d = offset
    lo,hi = observed
    return (("lower", (d, -b, a-c-lo)), ("upper", (-d, b, hi+c-a)))


def _apply_band(poly, rows):
    for _, (a, b, upper) in rows:
        poly = _clip(poly, (-a, -b, upper))
    return poly


def _cell_rows(x0, x1, y0, y1):
    return [
        (("chronology-bound", "calibration", "upper"), (1, 0, x1)),
        (("chronology-bound", "calibration", "lower"), (-1, 0, -x0)),
        (("chronology-bound", "deposition", "upper"), (0, 1, y1)),
        (("chronology-bound", "deposition", "lower"), (0, -1, -y0)),
    ]


def _wire_rows(rows):
    return [{"constraint": list(label), "coefficients": _wire((a, b)), "upper": format_q(upper)}
            for label, (a, b, upper) in rows]


def _merge(pieces):
    result = []
    for lo,hi in sorted(pieces):
        if result and lo <= result[-1][1]:
            result[-1] = result[-1][0],max(result[-1][1],hi)
        else:
            result.append((lo,hi))
    return list(map(_wire,result))


def _support(cells, affine):
    pieces, extremes = [], []
    for cell,poly in cells:
        if poly:
            ranked = sorted((_at_y(affine,p[1]),p) for p in poly)
            pieces.append((ranked[0][0],ranked[-1][0]))
            extremes.extend((value,point,cell) for value,point in (ranked[0],ranked[-1]))
    def witness(item):
        value,point,cell = item
        return {"value": format_q(value), "parameters": _wire(point), "calibration_cell": cell}
    return {"intervals": _merge(pieces), "minimum_witness": witness(min(extremes)) if extremes else None,
            "maximum_witness": witness(max(extremes)) if extremes else None}


def _interpret(support):
    if not support:
        return "EMPTY"
    lo,hi = Fraction(support[0][0]), Fraction(support[-1][1])
    if lo > 0:
        return "LEFT_EARLIER"
    if hi < 0:
        return "RIGHT_EARLIER"
    if lo == hi == 0:
        return "COINCIDENT"
    return "ORDER_NOT_STRICTLY_IDENTIFIED"


def evaluate_joint_chronology(request: bytes, *, adopted_digest: str, attachments: Mapping[str,bytes],
                              selected_heldout=None, include_cell_rows=False) -> dict:
    """Project correlated control bands onto event ages and left-minus-right calendar BP contrasts.

    The caller supplies the independently adopted request digest. Input attachment
    bytes are addressed by that request. Held-out and hypothesis-tuned controls
    are excluded from the fitted polygons. The all-held-out diagnostic imposes
    every held-out band on the same feasible parameters of each history.
    A composed study may request a separately adopted subset of withheld
    controls with distinct declared families. The fitter uses the same bands
    in either case. A composing verifier can request the labelled inequalities
    for every calibration cell, including cells with empty fitted support.
    """
    require(type(request) is bytes and raw_digest(request) == adopted_digest, "JOINT_CHRONOLOGY_REQUEST_PIN")
    q = decode(request,LIMITS)
    require(isinstance(attachments,Mapping), "JOINT_CHRONOLOGY_ATTACHMENTS")

    def original(key):
        require(type(key) is str and re.fullmatch(r"sha256:[0-9a-f]{64}",key), "JOINT_CHRONOLOGY_DIGEST")
        raw = attachments.get(key)
        require(type(raw) is bytes and len(raw) <= LIMITS.bytes and raw_digest(raw) == key, "JOINT_CHRONOLOGY_ORIGINAL")
        return raw

    return _interpret_dates(q, adopted_digest, original, attachments, selected_heldout, include_cell_rows)[0]


def _interpret_dates(q, adopted_digest, original, inventory, selected_heldout, include_cell_rows):
    """Interpret the dated originals supplied by the digest-verifying ingress."""
    _fields(q, ("format","request_id","model","calibration","controls","events","contrasts"))
    require(q["format"] == REQUEST, "JOINT_CHRONOLOGY_REQUEST")
    _id(q["request_id"])
    used = set()

    def read(key):
        value = decode(original(key), LIMITS)
        used.add(key)
        return value

    model,calibration = read(q["model"]),read(q["calibration"])
    yrange,histories = _model(model)
    knots,groups = _curve(calibration)
    require(model["deposition_parameter"] != calibration["calibration_parameter"], "JOINT_CHRONOLOGY_PARAMETER")
    events = {}
    for e in _rows(q["events"],32):
        entry = _location(e)
        require(entry["id"] not in events, "JOINT_CHRONOLOGY_EVENT")
        events[entry["id"]] = entry
    contrasts = {}
    for c in _rows(q["contrasts"],32):
        _fields(c,("id","left","right"))
        i = _id(c["id"])
        require(i not in contrasts and type(c["left"]) is str and type(c["right"]) is str
                and c["left"] in events and c["right"] in events and c["left"] != c["right"], "JOINT_CHRONOLOGY_CONTRAST")
        contrasts[i] = c
    controls = {}
    for r in _rows(q["controls"],64):
        _fields(r,("id","source","role"))
        i = _id(r["id"])
        require(type(r["role"]) is str and r["role"] in _ROLES and i not in controls, "JOINT_CHRONOLOGY_CONTROL")
        d = read(r["source"])
        _fields(d,("format","location","axis","observation","group"))
        require(d["format"] == CONTROL and type(d["group"]) is str and d["group"] in groups, "JOINT_CHRONOLOGY_CONTROL")
        loc = _location(d["location"])
        require(loc["id"] == i, "JOINT_CHRONOLOGY_CONTROL")
        epoch,scale = _axis(d["axis"])
        observed = sorted(epoch+scale*t for t in _interval(d["observation"]))
        controls[i] = {**loc,"role":r["role"],"raw":r["source"],"group":d["group"],"observed":observed}
    require(used == set(inventory), "JOINT_CHRONOLOGY_ATTACHMENT_INVENTORY")
    require(any(c["role"] == "fit" for c in controls.values()), "JOINT_CHRONOLOGY_FIT_CONTROLS")
    require(len(histories)*(len(knots)-1)*(len(controls)+len(events)+len(contrasts)) <= _MAX_CLIPS, "RESOURCE_LIMIT")
    fitted_families = {c["family"] for c in controls.values() if c["role"] in ("fit","tuned")}
    target_families = {e["family"] for e in events.values()}
    independent = {i: not (c["family"] in fitted_families | target_families)
                   for i,c in controls.items() if c["role"] == "withheld"}
    validation_ids = independent
    if selected_heldout is not None:
        selected = tuple(_id(i) for i in _rows(selected_heldout, 64))
        require(all(independent.get(i) for i in selected)
                and len({controls[i]["family"] for i in selected}) == len(selected),
                "JOINT_CHRONOLOGY_HELDOUT_SELECTION")
        validation_ids = dict.fromkeys(selected)
    reports = {}
    unions = {i: [] for i in contrasts}
    for hid,sections in histories.items():
        dates = {i:_age(c,sections) for i,c in controls.items()}
        event_ages = {i:_age(e,sections) for i,e in events.items()}
        cells,checked,affine_cells = [],[],[]
        withheld = {i:[] for i in validation_ids}
        for j,(x0,x1) in enumerate(zip(knots,knots[1:])):
            offsets = {}
            for g,vals in groups.items():
                slope = (vals[j+1]-vals[j])/(x1-x0)
                offsets[g] = vals[j]-slope*x0,slope
            y0,y1 = yrange
            poly = list(dict.fromkeys(((x0,y0),(x1,y0),(x1,y1),(x0,y1))))
            fit_rows = _cell_rows(x0, x1, y0, y1) if include_cell_rows else None
            for i,c in controls.items():
                if c["role"] == "fit":
                    band = _band_rows(dates[i], offsets[c["group"]], c["observed"])
                    poly = _apply_band(poly, band)
                    if include_cell_rows:
                        fit_rows.extend((("dated-control", i, side), row) for side, row in band)
            cells.append((j,poly))
            intersection = poly
            withheld_rows = []
            for i in validation_ids:
                c = controls[i]
                offset = offsets[c["group"]]
                if poly:
                    predicted = [_at_y(dates[i],y)-_at_y(offset,x) for x,y in poly]
                    withheld[i].append((min(predicted),max(predicted)))
                band = _band_rows(dates[i], offset, c["observed"])
                intersection = _apply_band(intersection, band)
                if include_cell_rows:
                    withheld_rows.extend((("dated-control", i, side), row) for side, row in band)
            checked.append((j,intersection))
            if include_cell_rows:
                affine_cells.append({
                    "calibration_cell": j,
                    "fit_rows": _wire_rows(fit_rows),
                    "withheld_rows": _wire_rows(withheld_rows),
                })
        output = {}
        for i,c in contrasts.items():
            left,right = event_ages[c["left"]],event_ages[c["right"]]
            v = _support(cells,(left[0]-right[0],left[1]-right[1]))
            output[i] = v
            unions[i].extend(tuple(map(Fraction,r)) for r in v["intervals"])
        individually_compatible = {}
        for i,predictions in withheld.items():
            low,high = controls[i]["observed"]
            individually_compatible[i] = any(lo <= high and low <= hi for lo,hi in predictions)
        reports[hid] = {
            "fit_support": [{"calibration_cell":j, "vertices":[_wire(point) for point in poly]} for j,poly in cells if poly],
            "events": {i:_support(cells,age) for i,age in event_ages.items()}, "contrasts": output,
            "withheld_prediction_bp_years": {i:_merge(p) for i,p in withheld.items()},
            "individually_heldout_compatible": individually_compatible,
            "joint_heldout_compatible": any(poly for _,poly in checked) if withheld else None,
            "fit_and_heldout_support": [{"calibration_cell":j, "vertices":[_wire(point) for point in poly]}
                                        for j,poly in checked if poly] if withheld else None,
            **({"affine_cells": affine_cells} if include_cell_rows else {})}
    unions = {i:_merge(ranges) for i,ranges in unions.items()}
    surviving = [hid for hid,r in reports.items() if r["fit_support"]]
    compatible = [hid for hid,r in reports.items() if r["joint_heldout_compatible"]]
    resolution = ("CONTRADICTORY_FIT_CONTROLS" if not surviving else
                  "JOINT_HELDOUT_CONTRADICTION" if validation_ids and not compatible else "CONDITIONAL_SUPPORT")
    report = {"format":RESULT,"status":"OPEN","resolution":resolution,"request_id":q["request_id"],
            **({"selected_heldout_controls":list(validation_ids)} if selected_heldout is not None else {}),
            "request_sha256":adopted_digest,"model":q["model"],"calibration":q["calibration"],
            "axis":"calendar-year-BP1950","contrast_convention":"left-minus-right; positive means left is earlier",
            "parameter_order":[calibration["calibration_parameter"], model["deposition_parameter"]],
            "controls":{i:{"source":c["raw"],"role":c["role"],"family":c["family"],"calibration_group":c["group"],
                           "observed_bp_years":_wire(c["observed"])} for i,c in controls.items()},
            "heldout_distinct_declared_family":independent,"tuned_controls_excluded":[i for i,c in controls.items() if c["role"]=="tuned"],
            "declared_source_families_by_role": {role:sorted({c["family"] for c in controls.values() if c["role"] == role})
                                                 for role in sorted(_ROLES)},
            "histories":reports,"fit_compatible_histories":surviving,"fit_and_heldout_compatible_histories":compatible,
            "contrasts":{i:{"intervals":ranges,"order":_interpret(ranges)} for i,ranges in unions.items()},
            "posterior_probability_established":False,"empirical_confirmation_established":False,
            "physical_independence_established":False,"kernel_checked":False,"qualification_status":"NOT_QUALIFIED"}
    return report, histories, events
