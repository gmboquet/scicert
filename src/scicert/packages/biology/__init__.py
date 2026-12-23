"""Design-based vegetation occupancy over a predeclared finite set of quadrats."""
from collections.abc import Mapping
from fractions import Fraction
from functools import lru_cache
from math import comb
import re

from scicert.core.codec import decode, raw_digest
from scicert.core.errors import require
from scicert.numerics.finite_population import lower_success_count, subset_from_rank
from scicert.numerics.rational import format_q, rational

from scicert.packages.answer_outputs import Category, Enclosure

NAME = "biology"
VERSION = "1.0"

ANSWER_OUTPUTS = {"vegetation_quadrat_occupancy": {
    "decision": Category("decision"), "occupied_fraction": Enclosure("occupied_fraction_range", unit="1"),
    "occupied_area": Enclosure("occupied_area_range", unit_field="area_unit"),
}}
OPERATOR = "vegetation_quadrat_occupancy"
PINS = ("survey_digest","observations_digest","audit_design_digest","draw_digest","audit_digest")
CONSTRUCTORS = {OPERATOR: (*PINS,"taxon","area_unit","minimum_fraction","risk")}
INFERENCE = {OPERATOR}
VALIDATION = set()
REQUEST = "scicert-vegetation-quadrat-occupancy-request/1"
SURVEY = "scicert-vegetation-quadrat-frame/1"
FRAME = "scicert-equal-area-survey-coordinates/1"
OBSERVATIONS = "scicert-field-quadrat-vegetation-detections/1"
DESIGN = "scicert-stratified-quadrat-audit-design/1"
DRAW = "scicert-stratified-quadrat-subset-ranks/1"
AUDIT = "scicert-quadrat-reference-observations/1"
STRATA = ("detected","not-detected","not-surveyed")
AREA_SCALES = {"m2":1,"ha":10000}


def _label(x):
    return type(x) is str and x and x.strip() == x


def _pin(x):
    return type(x) is str and re.fullmatch(r"sha256:[0-9a-f]{64}",x)


def check_arguments(profile, value):
    require(profile == OPERATOR and isinstance(value,Mapping), "VEGETATION_CONSTRUCTOR")
    if "format" in value:
        require(value["format"] == "scicert-language-vegetation-quadrat-occupancy/1", "VEGETATION_CONSTRUCTOR")
    require(set(value)-{"format"} == set(CONSTRUCTORS[profile]) and all(_pin(value[k]) for k in PINS),
            "VEGETATION_ORIGINAL_PINS")
    require(_label(value["taxon"]) and type(value["area_unit"]) is str and value["area_unit"] in AREA_SCALES,
            "VEGETATION_TARGET")
    require(0 <= rational(value["minimum_fraction"]) <= 1 and 0 < rational(value["risk"]) < 1,
            "VEGETATION_TARGET_RANGE")


def _fields(doc, fmt, names):
    require(type(doc) is dict and doc.keys() == {"format",*names} and doc["format"] == fmt, "VEGETATION_RECORD_FIELDS")


def _areas(survey, read, document):
    frame = document(survey["frame"])
    _fields(frame,FRAME,("map_definition","coordinate_unit","projection"))
    require(frame["projection"] == "equal-area-cartesian" and frame["coordinate_unit"] in ("m","km"),
            "VEGETATION_AREA_FRAME")
    read(frame["map_definition"])
    scale = 1 if frame["coordinate_unit"] == "m" else 1000
    rectangles,areas = {},{}
    require(type(survey["quadrats"]) is list and 1 <= len(survey["quadrats"]) <= 512, "VEGETATION_SURVEY_ROSTER")
    for row in survey["quadrats"]:
        require(type(row) is dict and row.keys() == {"quadrat","rectangle"} and _label(row["quadrat"]) and
                row["quadrat"] not in rectangles and type(row["rectangle"]) is list and len(row["rectangle"]) == 4,
                "VEGETATION_QUADRAT")
        x0,x1,y0,y1 = (rational(q,128) for q in row["rectangle"])
        require(x0 < x1 and y0 < y1, "VEGETATION_QUADRAT_AREA")
        require(all(x1 <= a or b <= x0 or y1 <= c or d <= y0 for a,b,c,d in rectangles.values()),
                "VEGETATION_OVERLAPPING_QUADRATS")
        rectangles[row["quadrat"]] = x0,x1,y0,y1
        areas[row["quadrat"]] = (x1-x0)*(y1-y0)*scale*scale
    return areas


def _readings(doc, expected_ids, statuses):
    rows = doc["records"]
    require(type(rows) is list and len(rows) == len(expected_ids), "VEGETATION_ATTEMPT_ROSTER")
    table = {}
    for row in rows:
        require(type(row) is dict and row.keys() == {"quadrat","state"} and _label(row["quadrat"]) and
                row["quadrat"] in expected_ids and row["quadrat"] not in table and row["state"] in statuses,
                "VEGETATION_ATTEMPT_ROSTER")
        table[row["quadrat"]] = row["state"]
    return table


def _stratum(units, audited, readings, areas, alpha):
    n, population = len(audited),len(units)
    present = [site for site in audited if readings[site] == "present"]
    absent = [site for site in audited if readings[site] == "absent"]
    if not present and not absent:
        all_area = sum((areas[s] for s in units),Fraction())
        return [0,population],{"lower":(Fraction(),[]),"upper":(all_area,sorted(units))},Fraction(),all_area
    key = lambda site: (areas[site],site)
    missing = sorted((site for site in audited if readings[site] == "unresolved"), key=key)
    remaining = sorted(set(units)-set(audited),key=key)
    confirmed_area = sum((areas[s] for s in present),Fraction())
    ends = {}
    counts = [population,0]
    @lru_cache(maxsize=None)
    def lower(k):
        return lower_success_count(population,n,k,alpha)
    # Complete unresolved reference calls jointly. For each completion count,
    # the least and greatest areas select the corresponding smallest/largest
    # audited and unaudited quadrats. Each bound has a concrete occupancy map.
    for extra in range(len(missing)+1):
        k = len(present)+extra
        low, high = lower(k), population-lower(n-k)
        counts = [min(counts[0],low),max(counts[1],high)]
        for side,total in (("lower",low),("upper",high)):
            outside = total-k
            if side == "lower":
                selected = missing[:extra]+remaining[:outside]
            else:
                selected = missing[len(missing)-extra:]+remaining[len(remaining)-outside:]
            area = confirmed_area + sum(areas[s] for s in selected)
            if side not in ends or (area < ends[side][0] if side == "lower" else area > ends[side][0]):
                ends[side] = area,sorted(present+selected)
    return counts,ends,confirmed_area,sum((areas[s] for s in units if s not in absent),Fraction())


def verify(profile, value, store, request_bytes):
    check_arguments(profile,value)
    require(type(request_bytes) is bytes and isinstance(store,Mapping), "SCIENTIFIC_INDEPENDENT_REQUEST_REQUIRED")
    require(decode(request_bytes) == {"format":REQUEST,**{k:value[k] for k in CONSTRUCTORS[profile]}}, "VEGETATION_REQUEST_TARGET")
    used = set()
    def read(pin):
        require(_pin(pin), "VEGETATION_ORIGINAL")
        data = store.get(pin)
        require(type(data) is bytes and data and raw_digest(data) == pin, "VEGETATION_ORIGINAL")
        used.add(pin)
        return data
    def document(pin):
        return decode(read(pin))

    survey,field,design,draw,audit = (document(value[k]) for k in PINS)
    _fields(survey,SURVEY,("taxon","window","frame","field_method","reference_method","quadrats"))
    require(survey["taxon"] == value["taxon"] and _label(survey["window"]) and
            survey["field_method"] != survey["reference_method"], "VEGETATION_SURVEY_SUPPORT")
    for k in ("field_method","reference_method"):
        read(survey[k])
    areas = _areas(survey,read,document)
    _fields(field,OBSERVATIONS,("survey","taxon","window","method","records"))
    _fields(audit,AUDIT,("survey","taxon","window","method","draw","records"))
    for doc,method in ((field,"field_method"),(audit,"reference_method")):
        require(doc["survey"] == value["survey_digest"] and doc["method"] == survey[method] and
                all(doc[k] == survey[k] for k in ("taxon","window")), "VEGETATION_ACQUISITION_SUPPORT")
    preliminary = _readings(field,areas,STRATA)
    _fields(design,DESIGN,("survey","observations","rule","sample_sizes","risk"))
    _fields(draw,DRAW,("audit_design","ranks"))
    require(design["survey"] == value["survey_digest"] and design["observations"] == value["observations_digest"] and
            design["rule"] == "uniform-without-replacement-within-field-call-strata" and design["risk"] == value["risk"] and
            draw["audit_design"] == value["audit_design_digest"] and audit["draw"] == value["draw_digest"],
            "VEGETATION_AUDIT_DESIGN")
    require(all(type(m) is dict and m.keys() == set(STRATA) for m in (design["sample_sizes"],draw["ranks"])),
            "VEGETATION_AUDIT_STRATA")
    rosters,audited = {},{}
    for s in STRATA:
        units = [name for name in areas if preliminary[name] == s]
        n = design["sample_sizes"][s]
        rank = draw["ranks"][s]
        require(type(n) is int and 0 <= n <= len(units) and type(rank) is str and len(rank) <= 155 and
                re.fullmatch(r"0|[1-9][0-9]*",rank) and int(rank) < comb(len(units),n), "VEGETATION_AUDIT_DRAW")
        rosters[s],audited[s] = units,subset_from_rank(units,n,int(rank))
    references = _readings(audit,{x for row in audited.values() for x in row},("present","absent","unresolved"))
    total_area = sum(areas.values())
    scale = AREA_SCALES[value["area_unit"]]
    per = rational(value["risk"])/(2*sum(bool(v) for v in rosters.values()))
    lower,upper,logical_lower,logical_upper = (Fraction() for _ in range(4))
    maps = {"lower":[],"upper":[]}
    summary = {}
    for s in STRATA:
        units = rosters[s]
        if not units:
            continue
        counts,ends,lo,hi = _stratum(units,audited[s],references,areas,per)
        lower += ends["lower"][0]
        upper += ends["upper"][0]
        logical_lower += lo
        logical_upper += hi
        for side in maps:
            maps[side].extend(ends[side][1])
        summary[s] = {"registered_quadrats":len(units),"audited_quadrats":audited[s],
                      "unresolved_reference":sorted(x for x in audited[s] if references[x]=="unresolved"),
                      "occupied_quadrat_count_range":counts,
                      "occupied_area_range":[format_q(ends[side][0]/scale) for side in ("lower","upper")]}
    target = rational(value["minimum_fraction"])
    decision = "AT_LEAST_REGISTERED_FRACTION" if lower >= target*total_area else (
               "BELOW_REGISTERED_FRACTION" if upper < target*total_area else "THRESHOLD_UNRESOLVED")
    result = {"format":"scicert-vegetation-quadrat-occupancy-result/1","decision":decision,"taxon":value["taxon"],
              "window":survey["window"],"frame":survey["frame"],"area_unit":value["area_unit"],"registered_area":format_q(total_area/scale),
              "occupied_area_range":[format_q(v/scale) for v in (lower,upper)],"occupied_fraction_range":[format_q(v/total_area) for v in (lower,upper)],
              "reference_only_fraction_range":[format_q(v/total_area) for v in (logical_lower,logical_upper)],
              "minimum_fraction":value["minimum_fraction"],"risk":value["risk"],"per_stratum_tail_risk":format_q(per),
              "strata":summary,"feasible_occupied_quadrats":{k:sorted(v) for k,v in maps.items()},"originals":sorted(used),
              "estimand":"area-weighted fraction of the registered quadrats containing the taxon within the census window",
              "coverage_premises":"fixed vegetation status, correct resolved reference calls and equal-area map, uniform audit ranks within fixed field strata before reference outcomes",
              "uniform_randomization_attested":False,"plant_cover_fraction_established":False,"wider_habitat_representativeness_established":False,
              "empirical_qualification_established":False}
    return {"status":"OPEN","request_sha256":raw_digest(request_bytes),profile:result}
