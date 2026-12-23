"""First-order source-rock conversion under dated burial and thermal alternatives.

The shared chronology determines each residence time. Temperature is constant
within a stage and equals surface temperature plus gradient times burial depth.
Over a stage the unconverted fraction changes by exp(-k*years), where
k=A*exp(-theta/T). Observations use a declared affine maturity-index operator
with a bounded residual. All model comparisons are conditional on these laws.
"""
from collections.abc import Mapping
from fractions import Fraction
from functools import lru_cache

from scicert.core.codec import decode, raw_digest
from scicert.core.errors import require
from scicert.numerics.dynamics_certificates import _exp_upper
from scicert.numerics.exp_witness import exp_lower
from scicert.numerics.rational import format_q
from . import joint_chronology as dates
from .chronology_proxy import _chronology


REQUEST = "scicert-basin-thermal-history-request/1"
MODEL = "scicert-source-rock-thermal-histories/1"
OBSERVATION = "scicert-source-rock-maturity-acquisition/1"
RESULT = "scicert-basin-thermal-history-result/1"
LAW = "first-order-Arrhenius/equilibrium-geothermal-gradient/1"
_SCALE = 1 << 192
_DEGREE = 32


def _fields(doc, keys):
    require(type(doc) is dict and set(doc) == set(keys), "BASIN_THERMAL_FIELDS")


def _round(value, up):
    v = value*_SCALE
    return Fraction(-(-v.numerator//v.denominator) if up else v.numerator//v.denominator, _SCALE)


@lru_cache(maxsize=2048)
def _survival(z):
    """Enclose exp(-z) with range reduction, Taylor bounds and outward squaring."""
    require(z >= 0, "BASIN_THERMAL_DOSE")
    if z == 0:
        return Fraction(1),Fraction(1)
    if z >= 192:
        # exp(1) >= 2, so this bound holds without representing exponentially
        # large rational denominators for highly saturated conversions.
        return Fraction(0),Fraction(1,_SCALE)
    n = 0
    while z > 1:
        z /= 2
        n += 1
    low = _round(1/_exp_upper(z,_DEGREE),False)
    high = _round(1/exp_lower(z,_DEGREE,Fraction(1)),True)
    for _ in range(n):
        low,high = _round(low*low,False),_round(high*high,True)
    return low,high


def _conversion(dose):
    return 1-_survival(dose[0])[1],1-_survival(dose[1])[0]


def _observable_name(s):
    require(s in ("transformed-fraction","vitrinite-reflectance-percent"),"BASIN_THERMAL_OBSERVABLE")
    return s


def _measurements(rows, read, formation, observable, checkpoints):
    samples = {}
    for registration in dates._rows(rows,48):
        _fields(registration,("sample","source","partition","family"))
        sample = dates._id(registration["sample"])
        partition = registration["partition"]
        require(sample not in samples and partition in ("fit","heldout","tuned"),"BASIN_THERMAL_SAMPLE")
        d = read(registration["source"])
        _fields(d,("format","sample","formation","after_event","family","method","observable","status","interval"))
        require(d["format"] == OBSERVATION and d["sample"] == sample and d["formation"] == formation
                and d["observable"] == observable and type(d["after_event"]) is str and d["after_event"] in checkpoints
                and dates._id(registration["family"]) == d["family"], "BASIN_THERMAL_SAMPLE")
        dates._id(d["method"])
        if d["status"] == "missing":
            require(d["interval"] is None,"BASIN_THERMAL_OBSERVATION")
            interval = None
        else:
            require(d["status"] == "observed","BASIN_THERMAL_OBSERVATION")
            interval = dates._interval(d["interval"])
            require(interval[0] >= 0 and (observable != "transformed-fraction" or interval[1] <= 1),
                    "BASIN_THERMAL_OBSERVATION")
        samples[sample]={**d,"partition":partition,"source":registration["source"],"band":interval}
    return samples


def _scenarios(doc, checkpoints):
    _fields(doc,("format","law","formation","initial_unconverted_fraction","observable","observation_method",
                 "initial_organic_potential_kg_per_tonne","histories"))
    require(doc["format"] == MODEL and doc["law"] == LAW and doc["initial_unconverted_fraction"] == "1/1",
            "BASIN_THERMAL_LAW")
    dates._id(doc["formation"])
    observable = _observable_name(doc["observable"])
    dates._id(doc["observation_method"])
    mass = dates._interval(doc["initial_organic_potential_kg_per_tonne"])
    require(0 <= mass[0] <= mass[1] <= 1000,"BASIN_THERMAL_SOURCE_POTENTIAL")
    alternatives = {}
    for h in dates._rows(doc["histories"],16):
        _fields(h,("id","frequency_per_year","activation_temperature_K","observation_operator","stages"))
        key = dates._id(h["id"])
        freq,theta = (dates._number(h[k]) for k in ("frequency_per_year","activation_temperature_K"))
        require(key not in alternatives and freq > 0 and theta > 0,"BASIN_THERMAL_KINETICS")
        op = h["observation_operator"]
        _fields(op,("intercept","slope","absolute_error"))
        offset,slope,err = (dates._number(op[k]) for k in ("intercept","slope","absolute_error"))
        require(offset >= 0 and slope > 0 and err >= 0,"BASIN_THERMAL_OPERATOR")
        if observable == "transformed-fraction":
            require(offset == 0 and slope == 1,"BASIN_THERMAL_OPERATOR")
        stages = dates._rows(h["stages"],24)
        require(len(stages) == len(checkpoints)-1,"BASIN_THERMAL_STAGE_INVENTORY")
        rates,temperatures = [],[]
        for i,stage in enumerate(stages):
            _fields(stage,("older_event","younger_event","burial_m","surface_K","gradient_K_per_m"))
            require([stage["older_event"],stage["younger_event"]] == checkpoints[i:i+2],"BASIN_THERMAL_STAGE_INVENTORY")
            burial,surface,grad = (dates._number(stage[k]) for k in ("burial_m","surface_K","gradient_K_per_m"))
            require(burial >= 0 and surface > 0 and grad >= 0,"BASIN_THERMAL_TEMPERATURE")
            temp = surface+grad*burial
            rates.append(tuple(freq*p for p in _survival(theta/temp)))
            temperatures.append(temp)
        alternatives[key] = {"rates":rates,"temperatures":temperatures,"operator":(offset,slope,err)}
    return mass,alternatives


def _at(pair, y):
    return pair[0]+pair[1]*y


def _measured_rows(samples, role):
    return {k:s for k,s in samples.items() if s["partition"] == role and s["band"] is not None}


def _constrain(poly, dose, observation, operator):
    """Use necessary exponential inequalities to clip all measurements jointly.

    For 0<L<=conversion<=U<1 the equivalent dose interval is
    [-log(1-L), -log(1-U)]. The lower dose uses the lower log enclosure;
    the upper uses the upper enclosure. The surviving polygon is an OUTER
    set; an empty polygon is decisive.
    """
    intercept,slope,error=operator
    lo=max(Fraction(0),(observation[0]-error-intercept)/slope)
    hi=min(Fraction(1),(observation[1]+error-intercept)/slope)
    if lo>hi or lo==1: # finite dose cannot convert all initially present mass
        return []
    low,high = dose
    if lo>0:
        threshold = _dose_threshold(lo)[0]
        poly=dates._clip(poly,(0,high[1],high[0]-threshold))
    if hi<1:
        threshold = _dose_threshold(hi)[1]
        if threshold is not None:
            poly=dates._clip(poly,(0,-low[1],threshold-low[0]))
    return poly


@lru_cache(maxsize=1024)
def _dose_threshold(fraction):
    """Outward enclosure of -log(1-fraction) using certified survival comparisons."""
    if fraction == 0:
        return Fraction(0),Fraction(0)
    target=1-fraction
    low,high=Fraction(0),Fraction(1)
    while _survival(high)[1] > target:
        low_test,_ = _survival(high)
        if low_test > target:
            low=high
        high *= 2
        if high >= 256:
            return low,None  # no finite certified upper bound in this profile
    for _ in range(32):
        mid=(low+high)/2
        slo,shi=_survival(mid)
        if slo > target:
            low=mid
        elif shi < target:
            high=mid
        else:
            break
    return low,high


def _ranges(poly, dose, mass, operator, observable):
    """Enclose accumulated dose and its monotone conversion at a single horizon."""
    if not poly:
        return None
    lower,upper=dose
    dlo=min(_at(lower,y) for _,y in poly)
    dhi=max(_at(upper,y) for _,y in poly)
    conv=_conversion((dlo,dhi))
    intercept,slope,err=operator
    index_high = intercept+slope*conv[1]+err
    if observable == "transformed-fraction":
        index_high = min(1,index_high)
    return {"dose":(dlo,dhi),"converted_fraction":conv,
            "unconverted_fraction":(1-conv[1],1-conv[0]),
            "converted_potential_kg_per_tonne":(mass[0]*conv[0],mass[1]*conv[1]),
            "remaining_potential_kg_per_tonne":(mass[0]*(1-conv[1]),mass[1]*(1-conv[0])),
            "observed_index":(max(0,intercept+slope*conv[0]-err),index_high)}


def _supports_all(poly, rows, accumulated, operator):
    # An existence witness uses the FORWARD enclosure for a concrete common
    # y and midpoint nominal index. Overlapping bands alone never prove a fit.
    if not poly or not rows:
        return None
    points=poly+[tuple(sum(p[i] for p in poly)/len(poly) for i in (0,1))]
    intercept,slope,error=operator
    for x,y in points:
        feasible=True
        for s in rows.values():
            low,high=accumulated[s["after_event"]]
            c0,c1=_conversion((_at(low,y),_at(high,y)))
            ol,oh=s["band"]
            # Every possible exact nominal index is within error of this band.
            if not ol-error <= intercept+slope*c0 <= intercept+slope*c1 <= oh+error:
                feasible=False
                break
        if feasible:
            return dates._wire((x,y))
    return None


def _run(cells, ages, thermal, fit, heldout, checkpoints, mass, observable):
    by_event = {k:[] for k in checkpoints[1:]}
    dose = [(Fraction(0),Fraction(0)), (Fraction(0),Fraction(0))]
    accumulated = {}
    for i,(older,younger) in enumerate(zip(checkpoints,checkpoints[1:])):
        duration = tuple(a-b for a,b in zip(ages[older],ages[younger]))
        for cell in cells:
            require(all(_at(duration,y) >= 0 for _,y in cell), "BASIN_THERMAL_REVERSED_TIME")
        dose = [tuple(v+k*d for v,d in zip(affine,duration)) for affine,k in zip(dose,thermal["rates"][i])]
        accumulated[younger] = dose
    operator = thermal["operator"]
    fit_polys, joint_polys, fit_witness, joint_witness = [],[],None,None
    all_rows = {**fit,**heldout}
    for cell in cells:
        fitted=cell
        for s in fit.values():
            fitted=_constrain(fitted,accumulated[s["after_event"]],s["band"],operator)
        if fitted:
            fit_polys.append(fitted)
            fit_witness = fit_witness or _supports_all(fitted,fit,accumulated,operator)
            for event in checkpoints[1:]:
                by_event[event].append(_ranges(fitted,accumulated[event],mass,operator,observable))
        joint=fitted
        for s in heldout.values():
            joint=_constrain(joint,accumulated[s["after_event"]],s["band"],operator)
        if joint:
            joint_polys.append(joint)
            joint_witness = joint_witness or _supports_all(joint,all_rows,accumulated,operator)
    estimates = {}
    for e,parts in by_event.items():
        estimates[e] = {k: dates._merge([p[k] for p in parts]) for k in parts[0]} if parts else {}
    def decision(polys,witness,rows):
        if not cells:
            return "NO_DATED_CHRONOLOGY"
        if not rows:
            return "NO_MEASUREMENTS"
        return "DISCONFIRMED" if not polys else "WITNESSED_COMPATIBLE" if witness else "UNRESOLVED"
    comparisons = {}
    for sample,record in heldout.items():
        # Compare against the prior fit prediction. A forecast enclosure crossing the
        # observed band cannot by itself establish existence of a compatible history.
        bands = estimates[record["after_event"]].get("observed_index", [])
        measured_low,measured_high = record["band"]
        bounds = [tuple(map(Fraction,band)) for band in bands]
        overlaps = any(low <= measured_high and measured_low <= high for low,high in bounds)
        contained = bool(bounds) and all(measured_low <= low <= high <= measured_high for low,high in bounds)
        comparisons[sample] = {"predicted_index_after_fit":bands, "observed":dates._wire(record["band"]),
                               "overlaps_prediction_outer_set":overlaps, "prediction_contained_in_observed_band":contained}
    return {"temperature_kelvin":list(map(format_q,thermal["temperatures"])),
            "rate_per_year":[dates._wire(r) for r in thermal["rates"]],
            "predictions_after_fit":estimates,
            "heldout_measurements":comparisons,
            "fit_decision":decision(fit_polys,fit_witness,fit),"fit_parameter_witness":fit_witness,
            "fit_outer_polygons":[[dates._wire(p) for p in poly] for poly in fit_polys],
            "joint_fit_heldout_decision":decision(joint_polys,joint_witness,heldout),
            "joint_parameter_witness":joint_witness if heldout else None,
            "joint_outer_polygons":[[dates._wire(p) for p in poly] for poly in joint_polys] if heldout else []}


def evaluate_basin_thermal_history(request: bytes, *, adopted_digest: str, attachments: Mapping[str,bytes]) -> dict:
    """Recompute original date constraints, burial rates, conversion, and maturity observations."""
    require(type(request) is bytes and raw_digest(request) == adopted_digest,"BASIN_THERMAL_REQUEST_PIN")
    q=decode(request,dates.LIMITS)
    _fields(q,("format","request_id","formation","chronology","checkpoints_oldest_first","model","observations"))
    require(q["format"]==REQUEST and isinstance(attachments,Mapping),"BASIN_THERMAL_REQUEST")
    dates._id(q["request_id"])
    used=set()
    def raw(key):
        require(type(key) is str and key.startswith("sha256:"),"BASIN_THERMAL_DIGEST")
        data=attachments.get(key)
        require(type(data) is bytes and len(data)<=dates.LIMITS.bytes and raw_digest(data)==key,"BASIN_THERMAL_ORIGINAL")
        used.add(key)
        return data
    def document(key):
        return decode(raw(key),dates.LIMITS)
    chronology,sections,events=_chronology(raw,raw(q["chronology"]))
    model=document(q["model"])
    checkpoints=dates._rows(q["checkpoints_oldest_first"],25,2)
    require(all(type(e) is str and e in events for e in checkpoints) and len(set(checkpoints))==len(checkpoints),
            "BASIN_THERMAL_CHECKPOINTS")
    mass,histories=_scenarios(model,checkpoints)
    require(q["formation"]==model["formation"],"BASIN_THERMAL_FORMATION")
    samples=_measurements(q["observations"],document,q["formation"],model["observable"],checkpoints[1:])
    require(all(s["method"]==model["observation_method"] for s in samples.values()),"BASIN_THERMAL_METHOD")
    require(set(attachments)==used,"BASIN_THERMAL_ATTACHMENT_INVENTORY")
    fit,heldout=_measured_rows(samples,"fit"),_measured_rows(samples,"heldout")
    fit_families=set(chronology["declared_source_families_by_role"]["fit"]+chronology["declared_source_families_by_role"]["tuned"])
    fit_families.update(s["family"] for s in samples.values() if s["partition"] in ("fit","tuned"))
    overlaps=sorted({s["family"] for s in samples.values() if s["partition"]=="heldout"} & fit_families)
    results={}
    work = sum(len(h["fit_support"]) for h in chronology["histories"].values())*len(histories)*(len(samples)+len(checkpoints))
    require(work <= 32768,"RESOURCE_LIMIT")
    for dated_id,d in chronology["histories"].items():
        cells=[[tuple(map(Fraction,p)) for p in cell["vertices"]] for cell in d["fit_support"]]
        ages={e:dates._age(events[e],sections[dated_id]) for e in checkpoints}
        results[dated_id]={h:_run(cells,ages,thermal,fit,heldout,checkpoints,mass,model["observable"])
                           for h,thermal in histories.items()}
    decisions = [r["joint_fit_heldout_decision"] if heldout else r["fit_decision"]
                 for alternatives in results.values() for r in alternatives.values()]
    usable = [s for s in decisions if s != "NO_DATED_CHRONOLOGY"]
    resolution = ("NO_FEASIBLE_CHRONOLOGY" if not usable else "ALL_THERMAL_HISTORIES_DISCONFIRMED" if
                  all(s == "DISCONFIRMED" for s in usable) else "NO_MATURITY_MEASUREMENTS" if
                  not fit and not heldout else "CONDITIONAL_MATURITY_EVALUATION")
    return {"format":RESULT,"status":"OPEN","resolution":resolution,"request_id":q["request_id"],"request_sha256":adopted_digest,
            "formation":q["formation"],"chronology":q["chronology"],"chronology_resolution":chronology["resolution"],
            "burial_chronology_support":"fit-dated-controls-only","timeline_events":checkpoints,
            "model":q["model"],"source_digests":sorted(used),"scenarios":results,
            "observable":model["observable"],"observations":{k:{key:v for key,v in s.items() if key!="band"} for k,s in samples.items()},
            "shared_fit_or_tuned_heldout_families":overlaps,"heldout_families_disjoint":bool(heldout) and not overlaps,
            "numerics":"outward rational Taylor and geometric tail bounds, binary range reduction and monotone dose inversion",
            "initial_organic_potential_kg_per_tonne":dates._wire(mass),
            "physical_law_calibration_established":False,"native_kernel_checked":False,"charge_migration_established":False,
            "organic_facies_deposition_established":False,"source_rock_presence_established":False,
            "trap_seal_preservation_established":False,"reservoir_presence_established":False,"production_established":False,
            "qualification_status":"NOT_QUALIFIED"}
