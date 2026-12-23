"""Simultaneous bounds for joint detector reporting probabilities from independent attempts.

Condition on the true analog signals of a preregistered acquisition. Within
each kernel region the true distribution of the complete reporting mask must
be constant, and attempts must be independent conditional on those signals.
Given the true region memberships, a mask count is binomial. Truthful
metrology intervals can lower its certain count and increase its possible
trial denominator. Both changes make its one-sided lower bound conservative,
even when the precision of a reference or receipt depends on the outcome.
"""
from bisect import bisect_right
from collections import Counter
from fractions import Fraction
from itertools import product

from scicert.core.errors import require
from scicert.core.measures import unit
from . import error_law_calibration as error
from . import nonlinear_observation as nonlinear
from . import reporting_kernel
from . import vector_observations as vec


PLAN = "scicert-joint-mask-calibration-plan/1"
REGISTER = "scicert-joint-mask-calibration-trial-register/1"
ATTEMPTS = "scicert-multichannel-physical-attempt-log/1"
REFERENCE = "reporting_signal_reference"
LOG = "reporting_attempt_log"
ROLES = (REFERENCE, LOG)


def _masks(doc, roster, channels, plan):
    vec._fields(doc, ("format","role","case","regime","operator","reporting_kernel","acquisition","method","channels","trials","upstream"),
                "MASK_CALIBRATION_ATTEMPT_LOG")
    require(doc["format"] == ATTEMPTS and doc["role"] == LOG and all(doc[k] == plan[k] for k in
            ("case","regime","operator","reporting_kernel")) and all(doc[k] == plan["methods"][LOG][k]
            for k in ("acquisition","method")), "MASK_CALIBRATION_ATTEMPT_BINDING")
    for raw,channel in zip(nonlinear._rows(doc["channels"],len(channels),len(channels)),channels,strict=True):
        vec._fields(raw, nonlinear.CHANNEL, "MASK_CALIBRATION_CHANNEL")
        require(all(vec._same(raw[k],channel[k]) for k in ("id","quantity","support")) and
                unit(raw["unit"])[0] == unit(channel["unit"])[0], "MASK_CALIBRATION_CHANNEL")
    ids = [c["id"] for c in channels]
    masks = {}
    for row in nonlinear._rows(doc["trials"],len(roster),len(roster)):
        vec._fields(row, ("trial","family","time_shift_s","attempted_channels","reported"), "MASK_CALIBRATION_RECEIPT")
        key = row["trial"]
        require(type(key) is str and key in roster and key not in masks and
                (row["family"],vec._number(row["time_shift_s"])) == roster[key] and row["attempted_channels"] == ids,
                "MASK_CALIBRATION_ATTEMPT_INVENTORY")
        bits = nonlinear._rows(row["reported"],len(ids),len(ids))
        require(all(b is None or type(b) is bool for b in bits), "MASK_CALIBRATION_MASK")
        masks[key] = tuple(bits)
    return masks


def _counts(kernel, roster, refs, masks):
    possible, certain, hits, details = Counter(), Counter(), Counter(), {}
    for trial,(family,_) in roster.items():
        bounds = []
        for (_,edges), span in zip(kernel.axes,refs[trial],strict=True):
            ends = (0,len(edges)) if span is None else tuple(bisect_right(edges,x) for x in span)
            bounds.append(ends)
        mask = masks[trial]
        # Every potentially eligible trial counts once in this region's upper
        # denominator. Substituting the count of precisely located trials
        # would allow informative metrology to inflate success probabilities.
        for region in product(*(range(a,b+1) for a,b in bounds)):
            possible[region] += 1
        region = tuple(a for a,_ in bounds)
        if all(a == b for a,b in bounds):
            certain[region] += 1
            if None not in mask:
                hits[(region,mask)] += 1
        details[trial] = {"family":family,"possible_region_indices":[list(b) for b in bounds],
                          "attempted_report_mask":list(mask)}
    return possible, certain, hits, details


def calibrate(plan_key, register_key, *, study, operator, regime, forbidden, error_acquisitions,
              analogue_atoms, total_risk, bits, original, doc):
    study_plan = doc(plan_key)
    vec._fields(study_plan, ("format","case","regime","model","configuration","operator","joint_law","reporting_kernel",
                             "methods","trials"), "MASK_CALIBRATION_PLAN")
    require(study_plan["format"] == PLAN and study_plan["regime"] == regime and all(study_plan[k] == study[k] for k in
            ("case","model","configuration","operator","joint_law","reporting_kernel")), "MASK_CALIBRATION_PLAN_BINDING")
    register = doc(register_key)
    vec._fields(register, ("format","reporting_calibration_plan","streams"), "MASK_CALIBRATION_REGISTER")
    require(register["format"] == REGISTER and register["reporting_calibration_plan"] == plan_key,
            "MASK_CALIBRATION_REGISTER_BINDING")
    vec._fields(study_plan["methods"],ROLES,"MASK_CALIBRATION_METHODS")
    vec._fields(register["streams"],ROLES,"MASK_CALIBRATION_STREAMS")
    acquisitions = []
    for method in study_plan["methods"].values():
        vec._fields(method, ("acquisition","method"), "MASK_CALIBRATION_METHODS")
        vec._label(method["acquisition"])
        vec._label(method["method"])
        acquisitions.append(method["acquisition"])
    require(len(set(acquisitions)) == 2 and set(acquisitions).isdisjoint({study["acquisition"],*error_acquisitions}),
            "MASK_CALIBRATION_ACQUISITION_REUSE")
    require(plan_key != register_key and forbidden.isdisjoint((plan_key,register_key)), "MASK_CALIBRATION_SOURCE_OVERLAP")
    occupied = forbidden | {plan_key,register_key}
    roster = error._roster(study_plan,occupied,original,minimum=0)
    occupied.update(family for family,_ in roster.values())
    original_streams = {}
    for role,key in register["streams"].items():
        material = doc(key)
        require(type(material) is dict, "MASK_CALIBRATION_STREAMS")
        upstream = vec._fit_inputs(material.get("upstream"))
        require(key not in upstream and occupied.isdisjoint((key,*upstream)), "MASK_CALIBRATION_SOURCE_OVERLAP")
        for source in upstream:
            original(source)
        occupied.update((key,*upstream))
        original_streams[role] = material

    outputs = operator["outputs"]
    active = [i for i,p in enumerate(study["reporting_plan"]) if p["mode"] != "missing-by-design"]
    kernel = reporting_kernel.parse(doc(study["reporting_kernel"]),study,outputs,active)
    refs = error._stream(original_streams[REFERENCE],REFERENCE,roster,[outputs[j] for j,_ in kernel.axes],study_plan)
    masks = _masks(original_streams[LOG],roster,[outputs[j] for j in active],study_plan)
    possible, certain, hits, details = _counts(kernel,roster,refs,masks)
    n_masks = sum(len(row) for row in kernel.cells.values())
    per = total_risk/(analogue_atoms+n_masks)
    lower, summary = {}, []
    for region, distribution in sorted(kernel.cells.items()):
        n = possible[region]
        overlap = Fraction()
        bounds = []
        for mask, mass in sorted(distribution):
            k = hits[(region,mask)]
            if (n,k) not in lower:
                lower[(n,k)] = error._lower_mass(n,k,per,bits)
            l = lower[(n,k)]
            overlap += min(mass,l)
            bounds.append({"reported":list(mask),"nominal_mass":nonlinear._wire(mass),"certain_successes":k,
                           "simultaneous_mass_lower":nonlinear._wire(l)})
        # When there are no attempted channels only the empty mask exists.
        # Otherwise unobserved/unlisted masks may carry all remaining mass.
        tv = 1-overlap if active else Fraction()
        summary.append({"region":list(region),"definitely_in_region":certain[region],"possibly_in_region":n,
                        "conditional_tv_upper":nonlinear._wire(tv),"nominal_masks":bounds})
    gamma = max(Fraction(row["conditional_tv_upper"]) for row in summary)
    return gamma, per, {
        "reporting_calibration_plan":plan_key,"reporting_trial_register":register_key,
        "reporting_kernel":study["reporting_kernel"],"origin_streams":register["streams"],
        "regime":regime,"attempted_channels":[outputs[j]["id"] for j in active], "trial_count":len(roster),"trials":details,
        "axis_channel_order":[outputs[j]["id"] for j,_ in kernel.axes],"regions":summary,
        "uniform_conditional_tv_upper":nonlinear._wire(gamma),"elementary_mask_bounds":n_masks,
        "risk_allocation":{"analogue_atoms":analogue_atoms,"region_mask_probabilities":n_masks,
                           "per_probability_risk":nonlinear._wire(per),"total_calibration_risk":nonlinear._wire(total_risk)},
        "assumptions":"conditional on the true pre-report analog signals, independent attempts in one region have the same full-mask law at every signal and shared discrepancy, and that law transfers to the target acquisition",
        "metrology":"reference intervals contain the actual noisy analog signal even on attempts with no emitted values",
        "attempt_log":"the original acquisition inventories every preregistered instrument attempt, false records an attempted channel with no emitted value, and null records unreadable receipt status",
        "regions_without_possible_trials":[r["region"] for r in summary if r["possibly_in_region"] == 0],
        "within_region_homogeneity_empirically_established":False,"complete_and_truthful_attempt_log_independently_verified":False,
    }
