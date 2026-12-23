"""Condition stagewise petroleum charge on coeval plate access and tracer-calibrated migration.

The registered law assigns zero migration to a closed source-receiver route.
For an open route it assigns one connected-conduit survival fraction shared
by the stages through the requested checkpoint. The stagewise thermal source,
expulsion, capture, pre-existing trap inventory and spill retain their
original laws. Uncertain site positions and frame alternatives carry no
probability distribution. Threshold witnesses select one shared realization.
"""
from collections.abc import Mapping
from fractions import Fraction
from math import isqrt

from scicert.core.codec import decode, raw_digest
from scicert.core.errors import require
from scicert.numerics.rational import format_q
from . import basin_thermal_history as thermal
from . import chronology_proxy as proxy
from . import fossil_charge as fossil
from . import fossil_history_posterior as posterior
from . import joint_chronology as dates
from . import paleogeography as paleo
from . import reservoir_charge as charge

REQUEST = "scicert-paleogeographic-charge/1"
LAW = "scicert-stage-end-migration-law/1"
METHOD = "coeval-chord-access-and-common-tracer-survival/v1"
TRACER = "scicert-connected-conduit-tracer-recovery/1"


def _calibrate(law, stages, family_ids, original):
    lower = max(row["migration_survival"][0] for row in stages.values())
    upper = min(row["migration_survival"][1] for row in stages.values())
    samples = {}
    for key in dates._rows(law["tracer_acquisitions"], 32):
        trial = original(key)
        paleo._fields(trial, ("format","campaign","method","partition","conduit","sample","family","injected_kg","recovered_kg"))
        require(trial["format"] == TRACER and trial["partition"] == "fit" and trial["conduit"] == "independently-declared-connected"
                and (trial["campaign"],trial["method"]) == (law["calibration_campaign"],law["tracer_method"]),
                "PALEO_CHARGE_TRACER")
        sample, family = dates._id(trial["sample"]), dates._id(trial["family"])
        require(sample not in samples and family not in family_ids, "PALEO_CHARGE_TRACER_REUSE")
        injected = charge._bounded(trial["injected_kg"])
        recovered = charge._bounded(trial["recovered_kg"])
        require(injected[0] > 0, "PALEO_CHARGE_TRACER_INJECTION")
        a, b = recovered[0]/injected[1], recovered[1]/injected[0]
        lower, upper = max(lower,a), min(upper,b)
        samples[sample] = {
            "original": key, "family": family, "measured_recovered_fraction": dates._wire((a,b)),
            "injected_kg": dates._wire(injected), "recovered_kg": dates._wire(recovered),
        }
    if lower > upper:
        return None, samples

    # Exhibit the single fitted recovery fraction used by every mass witness.
    # For each trial choose admissible masses with recovered = eta * injected.
    efficiency = (lower + upper) / 2
    for trial in samples.values():
        injection_band = tuple(map(Fraction, trial["injected_kg"]))
        recovery_band = tuple(map(Fraction, trial["recovered_kg"]))
        injection = max(injection_band[0], recovery_band[0]/efficiency) if efficiency else injection_band[0]
        recovery = injection*efficiency
        require(injection <= injection_band[1] and recovery_band[0] <= recovery <= recovery_band[1],
                "PALEO_CHARGE_TRACER_FEASIBILITY")
        trial["witness_injected_kg"] = format_q(injection)
        trial["witness_recovered_kg"] = format_q(recovery)
    return (lower,upper), samples


def _distance_squared(paths, vectors, age, lo, hi, radius):
    """Range of squared coeval chord distance with no Cartesian product of site ages."""
    cuts = {lo, hi}
    ends = sorted(dates._at_y(age,y) for y in (lo,hi))
    for knots, _ in paths:
        require(knots[0] <= ends[0] <= ends[1] <= knots[-1], "PALEOGEOGRAPHY_FRAME_COVERAGE")
        if age[1]:
            cuts.update((k-age[0])/age[1] for k in knots if ends[0] < k < ends[1])
    if paths[0] == paths[1]:
        value = 2*radius*radius*(1-paleo._dot(*vectors))
        return value, value
    nodes = sorted(cuts)
    values = []
    for a, b in (list(zip(nodes,nodes[1:])) or [(lo,hi)]):
        # The two moving unit vectors have component polynomials N_i/D.
        # A common positive Bernstein denominator bounds 2R²(1 - left.right).
        entries = [[],[]]
        for axis in ((1,0,0),(0,1,0),(0,0,1)):
            for n in (0,1):
                entries[n].append(paleo._coefficients(paths[n],age,vectors[n],axis,a,b))
        total = paleo._product(entries[0][0][1], entries[1][0][1])
        sums = [sum(parts) for parts in zip(*(paleo._product(left[0],right[0])
                                             for left,right in zip(*entries,strict=True)),strict=True)]
        require(min(total) > 0, "PALEOGEOGRAPHY_ROTATION_STAGE")
        values.extend(2*radius*radius*(1-s/d) for s,d in zip(sums,total,strict=True))
    return max(Fraction(0),min(values)), min(4*radius*radius,max(values))


def _root(v, *, upper):
    scale = 1_000_000
    n = isqrt(v.numerator * scale*scale // v.denominator)
    if upper and n*n*v.denominator < v.numerator*scale*scale:
        n += 1
    return Fraction(n,scale)


def _stages(domain, ages, sites, paths, checkpoints, stages, efficiency, radius, reach, *, nominal=False):
    result, geometry = {}, {}
    lo, hi = domain
    loc_error = 0 if nominal else sum(s[2] for s in sites)
    for older,younger in zip(checkpoints[:-1],checkpoints[1:],strict=True):
        # Source anchor already deposited at stage start, receiving anchor by delivery.
        exists = [tuple(dates._at_y(horizon,y)-dates._at_y(ages[stage],y) for y in domain)
                  for horizon,stage in zip((sites[0][0],sites[1][0]),(older,younger),strict=True)]
        d0,d1 = _distance_squared(paths,[s[1] for s in sites],ages[younger],lo,hi,radius)
        if any(max(span)<0 for span in exists) or d0 > (reach+loc_error)**2:
            access, fraction = "CLOSED", charge.ZERO
        elif all(min(span)>=0 for span in exists) and (reach == 2*radius or
                                                      (reach >= loc_error and d1 <= (reach-loc_error)**2)):
            access, fraction = "OPEN", efficiency
        else:
            access, fraction = "UNRESOLVED", (Fraction(0),efficiency[1])
        result[younger] = {**stages[younger], "migration_survival":fraction}
        geometry[younger] = {
            "access": access,
            "delivery_age_bp_years": dates._wire(sorted(dates._at_y(ages[younger],y) for y in domain)),
            "distance_m": dates._wire((max(0,_root(d0,upper=False)-loc_error),
                                       min(2*radius,_root(d1,upper=True)+loc_error))),
            "migration_survival": dates._wire(fraction),
        }
    return result,geometry


def _mid(interval):
    middle = sum(interval)/2
    return middle,middle


def evaluate(request, *, adopted_digest, attachments):
    require(type(request) is bytes and raw_digest(request)==adopted_digest and isinstance(attachments,Mapping), "PALEO_CHARGE_REQUEST")
    q=decode(request,dates.LIMITS)
    paleo._fields(q,("format","joint_charge","paleogeography","migration_law","formation","trap","checkpoint","threshold_kg","refinement_depth"))
    require(q["format"]==REQUEST and type(q["refinement_depth"]) is int and 0<=q["refinement_depth"]<=12, "PALEO_CHARGE_REQUEST")
    threshold=dates._number(q["threshold_kg"])
    require(threshold>=0,"PALEO_CHARGE_THRESHOLD")
    used=set()

    def raw(key):
        proxy._digest_ref(key)
        data=attachments.get(key)
        require(type(data) is bytes and len(data)<=dates.LIMITS.bytes and raw_digest(data)==key,"PALEO_CHARGE_ORIGINAL")
        used.add(key)
        return data

    def doc(key):
        return decode(raw(key),dates.LIMITS)

    geo=doc(q["paleogeography"])
    geographic=paleo.evaluate(raw(q["paleogeography"]),adopted_digest=q["paleogeography"],attachments=attachments)
    used.update(geographic["originals"])
    joint=doc(q["joint_charge"])
    require(type(joint) is dict and all(joint.get(k)==q[k] for k in ("formation","trap","checkpoint","threshold_kg")),
            "PALEO_CHARGE_TARGET")
    physical=doc(joint.get("charge_request"))
    require(type(physical) is dict, "PALEO_CHARGE_TARGET")
    thermal_req=doc(physical.get("thermal_request"))
    require(type(thermal_req) is dict and geo["chronology"]==thermal_req.get("chronology"), "PALEO_CHARGE_SHARED_CHRONOLOGY")
    chronology=doc(geo["chronology"])
    _, histories=dates._model(doc(chronology["model"]))
    events={r["id"]:dates._location(r) for r in chronology["events"]}
    checkpoints=thermal_req.get("checkpoints_oldest_first")
    require(type(checkpoints) is list and 2 <= len(checkpoints) <= 25
            and all(type(c) is str for c in checkpoints) and q["checkpoint"] in checkpoints[1:], "PALEO_CHARGE_TARGET")
    model = doc(thermal_req.get("model"))
    thermal._scenarios(model, checkpoints)
    source_mass, initial, base_stages=charge._charge_parameters(doc(physical.get("charge_law")),model,checkpoints,q["formation"],q["trap"])
    checkpoints=checkpoints[:checkpoints.index(q["checkpoint"])+1]
    fit_stages={c:base_stages[c] for c in checkpoints[1:]}
    frames=doc(geo["frames"])
    radius,alternatives=paleo._frames(frames,raw)
    sites=[doc(geo[k]) for k in ("left_site","right_site")]
    parsed=[paleo._site(s,frames,events,radius) for s in sites]
    law=doc(q["migration_law"])
    paleo._fields(law,("format","method","formation","trap","source_site","receiver_site","source_acquisition","frames",
                       "maximum_chord_m","calibration_campaign","tracer_method","tracer_acquisitions"))
    require(law["format"]==LAW and law["method"]==METHOD and all(law[k]==q[k] for k in ("formation","trap"))
            and (law["source_site"],law["receiver_site"],law["frames"])==(geo["left_site"],geo["right_site"],geo["frames"]),
            "PALEO_CHARGE_ROUTE_BINDING")
    for key in ("calibration_campaign","tracer_method"):
        dates._id(law[key])
    reach=dates._number(law["maximum_chord_m"])
    require(0<=reach<=2*radius,"PALEO_CHARGE_REACH")
    fossil_request = doc(joint.get("fossil_request"))
    require(type(fossil_request) is dict, "PALEO_CHARGE_FOSSIL_REQUEST")
    study=doc(fossil_request.get("proxy_request"))
    require(type(study) is dict and study.get("chronology")==geo["chronology"] and type(study.get("observations")) is list,
            "PALEO_CHARGE_SHARED_CHRONOLOGY")
    samples, rows = proxy._observations(study["observations"], doc, events)
    anchor = rows.get(sites[0]["specimen"])
    require(anchor is not None and anchor["source"] == law["source_acquisition"] and anchor["role"] == "fit"
            and anchor["event"] == parsed[0][0]["id"] and anchor["count"] and anchor["count"][0] > 0,
            "PALEO_CHARGE_FOSSIL_ANCHOR")
    regimes = proxy._parse_process(doc(study.get("process")), samples, events)
    require(all(all(origin == anchor["event"] or weight == 0 for origin,weight in
                    regime.distribution(anchor["unit"], anchor)) for regime in regimes.values()),
            "PALEO_CHARGE_REWORKED_ANCHOR")
    families = {e["family"] for e in events.values()} | {doc(r["source"])["location"]["family"] for r in chronology["controls"]}
    families.update(r["family"] for r in study["observations"])
    observations = thermal_req.get("observations")
    require(type(observations) is list and all(type(r) is dict and type(r.get("family")) is str for r in observations),
            "PALEO_CHARGE_MATURITY_REGISTER")
    families.update(r["family"] for r in observations)
    efficiency,tracers=_calibrate(law,fit_stages,families,doc)

    ranges, witnesses, visits = {}, {}, 0
    access_witnesses = {c:{} for c in checkpoints[1:]}
    def visit(archive, climate, polygon, fits_all, ages, rates):
        nonlocal visits
        if efficiency is None:
            return
        rates = rates[:len(checkpoints)-1]
        anchors=[(dates._age(loc,histories[archive]),vec,err) for loc,vec,err in parsed]
        for name in geo["frames_by_history"][archive]:
            key=(archive,climate,name)
            paths=[alternatives[name][s["plate"]] for s in sites]
            pending=[(polygon,q["refinement_depth"])]
            while pending:
                points, depth=pending.pop()
                visits+=len(checkpoints)
                require(visits<=262144,"RESOURCE_LIMIT")
                domain=(min(p[1] for p in points),max(p[1] for p in points))
                stage,geometry=_stages(domain,ages,anchors,paths,checkpoints,fit_stages,efficiency,radius,reach)
                retained=charge._trajectory(domain,ages,checkpoints,rates,source_mass,initial,stage)[q["checkpoint"]]["retained"]
                if depth and (any(g["access"]=="UNRESOLVED" for g in geometry.values()) or retained[0]<threshold<=retained[1]):
                    middle=sum(domain)/2
                    for plane in ((0,1,-middle),(0,-1,middle)):
                        sub=dates._clip(points,plane)
                        if posterior._area(sub):
                            pending.append((sub,depth-1))
                    continue
                ranges.setdefault(key,[]).append(retained)
                if not fits_all or (len(witnesses)==2 and all(len(items)==2 for items in access_witnesses.values())):
                    continue
                point=tuple(sum(p[i] for p in points)/len(points) for i in (0,1))
                y=(point[1],point[1])
                selected={c:{k:_mid(v) for k,v in s.items()} for c,s in fit_stages.items()}
                realized,geometry=_stages(y,ages,anchors,paths,checkpoints,selected,_mid(efficiency),radius,reach,nominal=True)
                point_mass=charge._trajectory(y,ages,checkpoints,rates,_mid(source_mass),_mid(initial),realized)[q["checkpoint"]]["retained"]
                choice = {"archive":archive,"climate":climate,"frame":name,"thermal":joint["climate_to_thermal"][climate],
                          "shared_chronology_parameters":dates._wire(point),"survival_if_connected":format_q(_mid(efficiency)[0]),
                          "initial_stock_kg":format_q(_mid(initial)[0]),"source_mass_kg":format_q(_mid(source_mass)[0]),
                          "retained_mass_kg":dates._wire(point_mass),"stage_geometry":geometry,
                          "parameter_choice":"nominal site centres and midpoints of derived source mass, initial stock and stage intervals"}
                for checkpoint, g in geometry.items():
                    access_witnesses[checkpoint].setdefault(g["access"], choice)
                outcome="AT_LEAST" if point_mass[0]>=threshold else "BELOW" if point_mass[1]<threshold else None
                if outcome and outcome not in witnesses:
                    witnesses[outcome]=choice

    baseline=fossil._evaluate(raw(q["joint_charge"]),adopted_digest=q["joint_charge"],attachments=attachments,visit_compatible=visit)
    used.update(baseline["originals"])
    all_ranges=[interval for rows in ranges.values() for interval in rows]
    if efficiency is None:
        status="INCOMPATIBLE_TRACER_AND_MIGRATION_LAWS"
    elif baseline["resolution"]=="ZERO_CONDITIONING_EVIDENCE":
        status="NO_COMPATIBLE_POSITIVE_FIT_MASS"
    elif not all_ranges or baseline["conditional_probability"] is None:
        status="POSITIVE_CONDITIONING_MASS_UNRESOLVED"
    elif max(x[1] for x in all_ranges)<threshold:
        status="TARGET_EXCLUDED_ON_SHARED_SUPPORT"
    elif min(x[0] for x in all_ranges)>=threshold:
        status="TARGET_REQUIRED_ON_SHARED_SUPPORT"
    elif len(witnesses)==2:
        status="WITNESSED_THRESHOLD_AMBIGUITY"
    else:
        status="THRESHOLD_UNRESOLVED"
    heldout_dates = {row["chronology"]: row["joint_heldout_compatible"] for row in geographic["scenarios"]}
    scenarios = [
        {"archive":archive, "climate":climate, "frame":frame,
         "joint_heldout_dates_compatible":heldout_dates[archive], "retained_mass_enclosures_kg":dates._merge(intervals)}
        for (archive,climate,frame), intervals in sorted(ranges.items())
    ]
    return {
        "format": "scicert-paleogeographic-charge-result/1", "request": adopted_digest, "originals": sorted(used),
        "status": status, "threshold_kg": q["threshold_kg"], "formation": q["formation"], "trap": q["trap"],
        "checkpoint": q["checkpoint"], "shared_chronology": geo["chronology"],
        "maximum_chord_m": format_q(reach),
        "calibrated_connected_survival": None if efficiency is None else dates._wire(efficiency),
        "calibration_trials": tracers, "baseline_fit_evidence": baseline["dated_fossil_fit_evidence"],
        "fossil_maturity_conditioning_mass": baseline["conditioning_mass"],
        "maturity_condition": baseline["maturity_condition"],
        "maturity_rows_excluded_from_fit": baseline["maturity_rows_excluded_from_fit"],
        "dated_control_diagnostic": geographic["chronology_resolution"],
        "retained_mass_enclosures_kg": dates._merge(all_ranges),
        "witnesses": witnesses, "stage_access_witnesses": access_witnesses, "scenarios": scenarios,
        "scope": "adopted coeval stage-end chord cutoff and tracer transfer on positive fossil-fit and compatible maturity support",
        "migration_law": "single survival on open routes within registered stage priors through the checkpoint, zero delivery on closed routes",
        "calibration_semantics": "simultaneous bounded-mass constraints with no probability factor per trial or family",
        "plate_alternative_probabilities_established": False, "analogue_transfer_empirically_validated": False,
        "subsurface_flow_path_established": False, "reservoir_presence_established": False,
    }


def evaluate_source(source, store, request):
    require(type(request) is bytes,"SCIENTIFIC_INDEPENDENT_REQUEST_REQUIRED")
    q=decode(request,dates.LIMITS)
    require(type(q) is dict and all(q.get(k)==source[k+"_digest"] for k in ("joint_charge","paleogeography","migration_law"))
            and all(q.get(k)==source[k] for k in ("formation","trap","checkpoint"))
            and q.get("threshold_kg")==source["threshold"] and source["target_unit"]=="kg","SCIENTIFIC_PALEO_CHARGE_TARGET")
    return evaluate(request,adopted_digest=raw_digest(request),attachments=store)
