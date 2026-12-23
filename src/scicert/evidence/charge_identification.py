"""Identify ambiguity in retained charge when competing mechanisms induce the same upstream observations."""
from collections.abc import Mapping
from fractions import Fraction

from scicert.core.codec import decode, raw_digest
from scicert.core.errors import require
from scicert.numerics.rational import format_q
from . import basin_thermal_history as thermal
from . import chronology_proxy as proxy
from . import fossil_charge as joint
from . import joint_chronology as dates
from . import reservoir_charge as charge

REQUEST = "scicert-charge-identification-request/1"
OBSERVATION = "scicert-direct-trap-mass-acquisition/1"
RESULT = "scicert-charge-identification-result/1"


def _observation_families(study, dated, thermal_request, original):
    families = {row["family"] for row in dated["events"]}
    families.update(original(row["source"])["location"]["family"] for row in dated["controls"])
    families.update(row["family"] for row in study["observations"])
    families.update(row["family"] for row in thermal_request["observations"])
    return families


def evaluate(request, *, adopted_digest, attachments):
    require(type(request) is bytes and raw_digest(request) == adopted_digest and isinstance(attachments,Mapping),
            "CHARGE_IDENTIFICATION_REQUEST")
    q=decode(request,dates.LIMITS)
    thermal._fields(q,("format","left_request","right_request","formation","trap","checkpoint","material_gap_kg",
                       "direct_observation","measurement_method","absolute_error_kg"))
    require(q["format"]==REQUEST, "CHARGE_IDENTIFICATION_REQUEST")
    gap=dates._number(q["material_gap_kg"])
    error=dates._number(q["absolute_error_kg"])
    dates._id(q["measurement_method"])
    require(gap>0 and error>=0,"CHARGE_IDENTIFICATION_TOLERANCE")

    used=set()
    def raw(key):
        proxy._digest_ref(key)
        value=attachments.get(key)
        require(type(value) is bytes and len(value)<=dates.LIMITS.bytes and raw_digest(value)==key,"CHARGE_IDENTIFICATION_ORIGINAL")
        used.add(key)
        return value

    def doc(key):
        return decode(raw(key),dates.LIMITS)

    # Both submitted worlds use the same full chronology, fossil sampling and
    # thermal/maturity laws. The admitted charge transport is downstream and
    # has no feedback into any of those observables.
    sides=("left","right")
    nested={side:doc(q[side+"_request"]) for side in sides}
    left,right=(nested[side] for side in sides)
    require(type(left) is dict and type(right) is dict and "charge_request" in left and
            set(left)==set(right) and all(left[k]==right[k] for k in ("fossil_request","formation","trap","checkpoint","climate_to_thermal")
                                      if k in left) and
            all(left.get(k)==q[k] for k in ("formation","trap","checkpoint")), "CHARGE_IDENTIFICATION_SHARED_LAWS")
    charge_reqs={side:doc(nested[side]["charge_request"]) for side in sides}
    left_charge,right_charge=(charge_reqs[side] for side in sides)
    require(type(left_charge) is dict and type(right_charge) is dict and "charge_law" in left_charge and
            left_charge.keys()==right_charge.keys() and all(left_charge[k]==right_charge[k] for k in left_charge if k!="charge_law") and
            left_charge["charge_law"]!=right_charge["charge_law"],"CHARGE_IDENTIFICATION_SHARED_LAWS")
    # Full validation of the original nested packets precedes identification.
    other=joint.evaluate(raw(q["right_request"]),adopted_digest=q["right_request"],attachments=attachments)
    used.update(other["originals"])
    ask=doc(right_charge["thermal_request"])
    checkpoints=ask["checkpoints_oldest_first"]
    params={side:charge._charge_parameters(doc(v["charge_law"]),doc(ask["model"]),checkpoints,q["formation"],q["trap"])
            for side,v in charge_reqs.items()}
    measured=None
    if q["direct_observation"] is not None:
        require(q["direct_observation"] not in used,"CHARGE_IDENTIFICATION_REUSED_OBSERVATION")
        reading=doc(q["direct_observation"])
        thermal._fields(reading,("format","formation","trap","checkpoint","unit","value","method","family","partition","sample"))
        require(reading["format"]==OBSERVATION and reading["partition"]=="heldout" and reading["unit"]=="kg" and
                reading["method"]==q["measurement_method"] and all(reading[k]==q[k] for k in ("formation","trap","checkpoint")),
                "CHARGE_IDENTIFICATION_OBSERVATION")
        dates._id(reading["sample"])
        family=dates._id(reading["family"])
        study=doc(doc(right["fossil_request"])["proxy_request"])
        require(family not in _observation_families(study,doc(ask["chronology"]),ask,doc), "CHARGE_IDENTIFICATION_FAMILY_REUSE")
        measured=dates._number(reading["value"])
        require(measured>=0, "CHARGE_IDENTIFICATION_OBSERVATION")

    # Union full-cell outer mass ranges for every positive-fit fossil slab and
    # every possibly compatible fit maturity measurement. Midpoints are used
    # only as explicit witnesses inside a fully compatible positive-area cell.
    predictions={side:[] for side in sides}
    compatible=set()
    witness=None
    def visit(archive,climate,polygon,fit_for_all,ages,rates):
        nonlocal witness
        bounds=(min(y for _,y in polygon),max(y for _,y in polygon))
        point=tuple(sum(v[i] for v in polygon)/len(polygon) for i in (0,1))
        at_point={}
        for side in sides:
            def retained(y):
                return charge._trajectory(y,ages,checkpoints,rates,*params[side])[q["checkpoint"]]["retained"]
            predictions[side].append(retained(bounds))
            if fit_for_all:
                at_point[side]=retained((point[1],))
                lo,hi=at_point[side]
                if measured is None or measured-error<=lo<=hi<=measured+error:
                    compatible.add(side)
        if not fit_for_all or witness is not None:
            return
        l,r=at_point["left"],at_point["right"]
        separation=max(r[0]-l[1],l[0]-r[1])
        if separation>=gap:
            witness={"archive":archive,"climate":climate,"thermal_history":left["climate_to_thermal"][climate],
                     "shared_calibration_deposition":dates._wire(point),"retained_kg":{k:dates._wire(v) for k,v in at_point.items()},
                     "certified_gap_lower_kg":format_q(separation)}

    baseline=joint._evaluate(raw(q["left_request"]),adopted_digest=q["left_request"],attachments=attachments,visit_compatible=visit)
    used.update(baseline["originals"])
    # An empty or unresolved fit cannot witness non-identification.
    decisions={}
    ranges={}
    for side in sides:
        ranges[side]=dates._merge(predictions[side])
        if baseline["resolution"] == "ZERO_CONDITIONING_EVIDENCE":
            decisions[side] = "NO_POSITIVE_FIT_EVIDENCE"
        elif measured is not None and ranges[side] and all(b < measured-error or a > measured+error for a,b in predictions[side]):
            decisions[side]="EXCLUDED_BY_DIRECT_MEASUREMENT"
        elif side in compatible:
            decisions[side]="WITNESSED_COMPATIBLE"
        else:
            decisions[side]="UNRESOLVED"
    retained=[side for side in sides if decisions[side] in ("WITNESSED_COMPATIBLE", "UNRESOLVED")]
    status=("NO_FIT_EVIDENCE" if baseline["resolution"]=="ZERO_CONDITIONING_EVIDENCE" else
            "BOTH_MECHANISMS_EXCLUDED" if not retained else
            "DISTINGUISHED_IN_REGISTERED_PAIR" if len(retained)==1 and retained[0] in compatible else
            "MATERIAL_AMBIGUITY_BEFORE_DIRECT_MEASUREMENT" if witness else "UNRESOLVED")
    return {"format":RESULT,"request":adopted_digest,"originals":sorted(used),"resolution":status,
            "formation":q["formation"],"trap":q["trap"],"checkpoint":q["checkpoint"],"material_gap_kg":q["material_gap_kg"],
            "mechanisms":{side:v["charge_law"] for side,v in charge_reqs.items()},
            "shared_thermal_request":right_charge["thermal_request"],"shared_fossil_request":right["fossil_request"],
            "observation_equivalence_basis":"same upstream laws and climate pairing for every possible registered outcome, with no feedback from trap to source",
            "observational_equivalence_scope":
            "all registered original dated controls, fossil counts and maturity measurements under identical upstream laws",
            "conditioning_scope":"positive fossil fit mass and supported fitted maturity indicator",
            "upstream_observational_equivalence":True,"material_counterexample_before_direct_measurement":witness,
            "retained_mass_outer_kg":ranges,"direct_observation":q["direct_observation"],"mechanism_decisions":decisions,
            "retained_possibilities":retained,"causal_intervention_identified":False,"empirical_independence_established":False}
