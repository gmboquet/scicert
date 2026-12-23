"""Calibrate a full pre-preservation fossil opportunity from reference and effort records."""
from collections import Counter
from fractions import Fraction
from itertools import product

from scicert.core.errors import require
from scicert.numerics.rational import format_q
from . import chronology_proxy as proxy
from . import joint_chronology as dates
from .error_law_calibration import _lower_mass


PLAN = "scicert-fossil-reference-calibration-plan/1"
REGISTER = "scicert-fossil-calibration-register/1"
PROCEDURE = "scicert-prepreservation-fossil-assay/1"
SCOPE = "scicert-historical-fossil-assay-inventory/1"
STREAM = "scicert-fossil-calibration-acquisition/1"
ROLES = {"reference":("present",),"taphonomy":("preserved","recovered"),"classification":("positive",)}
PATHS = {truth:[p for p in product((False,True),repeat=3)
                if (not p[1] or p[0]) and (truth or not p[0])] for truth in (False,True)}


def _source(doc, role, procedure, roster):
    proxy._fields(doc, ("format","role","procedure","acquisition","method","trials","upstream"))
    require(doc["format"] == STREAM and doc["role"] == role and doc["method"] == procedure["methods"][role],
            "FOSSIL_CALIBRATION_ACQUISITION")
    dates._id(doc["acquisition"])
    table = {}
    for row in dates._rows(doc["trials"],1024, len(roster)):
        proxy._fields(row, ("trial","family","opportunities",*ROLES[role]))
        trial = row["trial"]
        require(type(trial) is str and trial in roster and trial not in table and row["family"] == roster[trial]
                and type(row["opportunities"]) is int and row["opportunities"] == 1, "FOSSIL_CALIBRATION_OPPORTUNITY")
        status = tuple(row[k] for k in ROLES[role])
        require(all(v is None or type(v) is bool for v in status), "FOSSIL_CALIBRATION_PATH")
        table[trial] = status
    return table


def _compatible(path, measured):
    return all(v is None or v == p for v,p in zip(measured,path,strict=True))


def _stage_rates(rows):
    def mass(selected):
        inside = [span for p,span in rows.items() if selected(p)]
        outside = [span for p,span in rows.items() if not selected(p)]
        return max(sum(l for l,_ in inside),1-sum(u for _,u in outside)), min(sum(u for _,u in inside),1-sum(l for l,_ in outside))

    def conditional(condition, outcome):
        den = mass(condition)
        if not den[1]:
            return {"probability_outer":None,"conditioning_mass_outer":dates._wire(den)}
        low,high = mass(lambda p: condition(p) and outcome(p))
        other_low,other_high = mass(lambda p: condition(p) and not outcome(p))
        lower = Fraction(low,low+other_high) if low+other_high else Fraction(1)
        upper = Fraction(high,high+other_low) if high+other_low else Fraction()
        return {"probability_outer":dates._wire((lower,upper)),"conditioning_mass_outer":dates._wire(den)}

    return {"preservation_probability":dates._wire(mass(lambda p:p[0])),
            "recovery_given_preservation":conditional(lambda p:p[0],lambda p:p[1]),
            "positive_call_given_recovered_target":conditional(lambda p:p[1],lambda p:p[2]),
            "positive_call_without_recovered_target":conditional(lambda p:not p[1],lambda p:p[2])}


def _bounds(roster, readings, risk, bits):
    possible = Counter()
    certain = {t:Counter() for t in PATHS}
    excluded = {t:Counter() for t in PATHS}
    opportunities = {}
    for trial in roster:
        truth, = readings["reference"][trial]
        measured = (*readings["taphonomy"][trial],*readings["classification"][trial])
        feasible = {t:[p for p in paths if _compatible(p,measured)] for t,paths in PATHS.items() if truth is None or truth == t}
        feasible = {t:paths for t,paths in feasible.items() if paths}
        require(bool(feasible), "FOSSIL_CALIBRATION_IMPOSSIBLE_PATH")
        opportunities[trial] = {"family":roster[trial],"prepreservation_reference":truth,"preserved_recovered_positive":list(measured)}
        for t,candidates in feasible.items():
            possible[t] += 1
            if len(feasible) != 1:
                continue
            for key in (*PATHS[t],"positive"):
                answers = {p[2] if key == "positive" else p == key for p in candidates}
                if answers == {True}:
                    certain[t][key] += 1
                if answers == {False}:
                    excluded[t][key] += 1
    # Both sides of every joint path and of the two endpoint call probabilities
    # share one risk. Ambiguous opportunities enlarge n and never create hits.
    per = risk/(2*sum(1+len(paths) for paths in PATHS.values()))
    bounds, effective = {}, {}
    cached = {}
    def lower(n,k):
        if (n,k) not in cached:
            cached[n,k] = _lower_mass(n,k,per,bits)
        return cached[n,k]
    for t,paths in PATHS.items():
        n = possible[t]
        rows = {k:(lower(n,certain[t][k]), 1-lower(n,excluded[t][k])) for k in (*paths,"positive")}
        lo,hi = rows.pop("positive")
        yes = [rows[p] for p in paths if p[2]]
        no = [rows[p] for p in paths if not p[2]]
        # Project the path-probability simplex on the probability of a call.
        effective[t] = max(lo,sum(a for a,_ in yes),1-sum(b for _,b in no)), min(hi,sum(b for _,b in yes),1-sum(a for a,_ in no))
        require(effective[t][0] <= effective[t][1], "FOSSIL_CALIBRATION_EMPTY_CONFIDENCE_SET")
        bounds[t] = rows
    report = {"opportunities":opportunities,"per_one_sided_bound_risk":format_q(per),
              "opportunity_count":len(roster),"conditional_paths":{}}
    for t,rows in bounds.items():
        report["conditional_paths"]["present" if t else "absent"] = {
            "possible_reference_opportunities":possible[t],"positive_call_interval":dates._wire(effective[t]),
            "derived_stage_bounds":_stage_rates(rows),
            "paths":[{"preserved":p[0],"recovered":p[1],"positive":p[2],"certain_hits":certain[t][p],
                      "probability_interval":dates._wire(interval)} for p,interval in rows.items()]}
    return bounds,effective,report


def witness(rows, positive):
    """Exhibit one joint preservation, recovery and call distribution with this endpoint rate."""
    allocated = {p:lo for p,(lo,_) in rows.items()}
    for called,total in ((True,positive),(False,1-positive)):
        paths = [p for p in rows if p[2] == called]
        remaining = total-sum(allocated[p] for p in paths)
        require(remaining >= 0,"FOSSIL_CALIBRATION_WITNESS")
        for p in paths:
            step = min(remaining,rows[p][1]-allocated[p])
            allocated[p] += step
            remaining -= step
        require(not remaining,"FOSSIL_CALIBRATION_WITNESS")
    return [{"preserved":p[0],"recovered":p[1],"positive":p[2],"probability":format_q(v)} for p,v in allocated.items()]


def calibrate(q, target, study, original, document, protected, families):
    plan, reg = document(q["calibration_plan"]),document(q["calibration_register"])
    proxy._fields(plan, ("format","proxy_request","regime","procedure","taxon","risk","dyadic_bits","refinement_depth","trials"))
    require(plan["format"] == PLAN and plan["proxy_request"] == target["proxy_request"] and
            all(q[k] == plan[k] for k in ("regime","risk")), "FOSSIL_CALIBRATION_BINDING")
    taxon = dates._id(plan["taxon"])
    procedure = document(plan["procedure"])
    proxy._fields(procedure, ("format","regime","taxon","reference_stage","effort_unit","methods"))
    require(procedure["format"] == PROCEDURE and procedure["taxon"] == taxon and procedure["regime"] == q["regime"]
            and procedure["reference_stage"] == "before-transport-and-preservation",
            "FOSSIL_CALIBRATION_PREPRESERVATION_REFERENCE")
    proxy._fields(procedure["methods"], ROLES)
    for key in [procedure["effort_unit"],*procedure["methods"].values()]:
        proxy._digest_ref(key)
        require(key not in protected, "FOSSIL_CALIBRATION_SOURCE_REUSE")
        original(key)
    proxy._fields(reg, ("format","calibration_plan","historical_scope","streams"))
    require(reg["format"] == REGISTER and reg["calibration_plan"] == q["calibration_plan"], "FOSSIL_CALIBRATION_REGISTER")
    scope = document(reg["historical_scope"])
    proxy._fields(scope, ("format","proxy_request","regime","taxon","procedure","fit_acquisitions"))
    fit = [r["acquisition"] for r in study["observations"] if r["role"] == "fit"]
    require(scope["format"] == SCOPE and all(scope[k] == plan[k] for k in ("proxy_request","regime","taxon","procedure"))
            and type(scope["fit_acquisitions"]) is list and all(type(k) is str for k in scope["fit_acquisitions"])
            and sorted(scope["fit_acquisitions"]) == sorted(fit), "FOSSIL_CALIBRATION_HISTORICAL_SCOPE")
    bits, depth = plan["dyadic_bits"],plan["refinement_depth"]
    risk = proxy._prob(q["risk"])
    require(0 < risk < 1 and type(bits) is int and 1<=bits<=32 and type(depth) is int and 0<=depth<=12,
            "FOSSIL_CALIBRATION_PRECISION")
    occupied = set(protected) | {reg["historical_scope"],plan["procedure"],procedure["effort_unit"],*procedure["methods"].values(),
                                  q["posterior_request"],q["calibration_plan"],q["calibration_register"]}
    roster = {}
    for row in dates._rows(plan["trials"],1024,0):
        proxy._fields(row, ("trial","family","genealogy"))
        trial,family = dates._id(row["trial"]), dates._id(row["family"])
        proxy._digest_ref(row["genealogy"])
        require(trial not in roster and family not in families and row["genealogy"] not in occupied, "FOSSIL_CALIBRATION_FAMILY_OVERLAP")
        original(row["genealogy"])
        occupied.add(row["genealogy"])
        families.add(family)
        roster[trial] = family
    proxy._fields(reg["streams"],ROLES)
    readings, acquisitions = {}, set()
    for role,key in reg["streams"].items():
        doc = document(key)
        require(type(doc) is dict and doc.get("procedure") == plan["procedure"], "FOSSIL_CALIBRATION_ACQUISITION")
        readings[role] = _source(doc,role,procedure,roster)
        upstream = dates._rows(doc["upstream"],64,0)
        for u in upstream:
            proxy._digest_ref(u)
        require(doc["acquisition"] not in acquisitions and len(set(upstream)) == len(upstream)
                and key not in upstream and occupied.isdisjoint([key,*upstream]), "FOSSIL_CALIBRATION_SOURCE_REUSE")
        acquisitions.add(doc["acquisition"])
        occupied.update([key,*upstream])
        for u in upstream:
            original(u)
    bounds, rates, report = _bounds(roster,readings,risk,bits)
    return bounds,rates,depth,{**report,"risk":q["risk"],"taxon":taxon,"procedure":plan["procedure"],
                               "historical_scope":reg["historical_scope"],"dyadic_bits":bits}
