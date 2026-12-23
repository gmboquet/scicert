"""Propagate calibrated fossil-observation uncertainty through dated competing histories."""
from collections import defaultdict
from collections.abc import Mapping
from dataclasses import dataclass
from fractions import Fraction
from functools import lru_cache
from itertools import product

from scicert.core.codec import decode, raw_digest
from scicert.core.errors import require
from scicert.numerics.rational import format_q
from . import chronology_proxy as proxy
from . import fossil_history_posterior as posterior
from . import fossil_process_calibration as calibration
from . import joint_chronology as dates

REQUEST = "scicert-calibrated-fossil-history/1"
PINS = ("posterior_request","calibration_plan","calibration_register")


@dataclass
class _Prepared:
    request: dict
    posterior_request: dict
    study: dict
    nominal: dict
    prior: dict
    cells: list
    path_bounds: dict
    response_rates: dict
    response_depth: int
    calibration: dict
    originals: set


def _mass_function(terms):
    @lru_cache(maxsize=8192)
    def tails(n,l,h,p):
        require(n*p.denominator.bit_length() <= proxy.MAX_SCORE_BITS, "RESOURCE_LIMIT")
        masses = proxy._binomial_registered_pmf(n,p,0)
        return proxy._bounded(sum(masses[l:])),proxy._bounded(sum(masses[h+1:]))

    work = 0
    def masses(s,f):
        nonlocal work
        by_history = {}
        for name,patterns in terms.items():
            lo = hi = Fraction()
            for observed,prior in patterns.items():
                work += 1
                require(work <= 4_000_000, "RESOURCE_LIMIT")
                a = b = prior
                for occurrence,n,l,h in observed:
                    work += n+1
                    require(work <= 4_000_000,"RESOURCE_LIMIT")
                    if l == 0 and h == n:
                        continue
                    # Both binomial upper tails increase with p. Their difference
                    # is the count-interval probability and need not be monotone.
                    p0,p1 = (occurrence*s[i]+(1-occurrence)*f[i] for i in range(2))
                    x0,y0 = tails(n,l,h,p0)
                    x1,y1 = tails(n,l,h,p1)
                    a = proxy._bounded(a*max(0,x0-y1))
                    b = proxy._bounded(b*min(1,x1-y0))
                lo,hi = proxy._bounded(lo+a),proxy._bounded(hi+b)
            by_history[name] = lo,hi
        return by_history

    return masses


def _response_boxes(rates, depth):
    pending = [(rates[True],rates[False],depth)]
    while pending:
        s,f,d = pending.pop()
        if d and max(s[1]-s[0],f[1]-f[0]) > 0:
            # One box supplies the same response rates to all deposits and all
            # competing histories. A finer partition keeps more of that dependence.
            if s[1]-s[0] >= f[1]-f[0]:
                mid = sum(s)/2
                pending.extend([((s[0],mid),f,d-1),((mid,s[1]),f,d-1)])
            else:
                mid = sum(f)/2
                pending.extend([(s,(f[0],mid),d-1),(s,(mid,f[1]),d-1)])
            continue
        yield s,f


def _bounds(terms, target, rates, paths, depth):
    masses = _mass_function(terms)
    def weighted_ratio(a,b):
        return proxy._bounded(a/(a+b)) if a+b else None

    low,high = Fraction(1),Fraction(0)
    witness, complete, possible = {},True,False
    visited = set()
    for s,f in _response_boxes(rates,depth):
        weights = masses(s,f)
        total_lo, total_hi = (sum(v[i] for v in weights.values()) for i in range(2))
        complete &= total_lo>0
        if not total_hi:
            continue
        possible = True
        a,b = weights[target]
        other_lo,other_hi = total_lo-a,total_hi-b
        floor, ceiling = weighted_ratio(a,other_hi), weighted_ratio(b,other_lo)
        low = min(low, Fraction(1) if floor is None else floor)
        high = max(high, Fraction(0) if ceiling is None else ceiling)
        for u,v in (*product(s,f),(sum(s)/2,sum(f)/2)):
            if (u,v) in visited:
                continue
            visited.add((u,v))
            exact = {name:value[0] for name,value in masses((u,u),(v,v)).items()}
            total = proxy._bounded(sum(exact.values()))
            if not total:
                continue
            p = proxy._bounded(exact[target]/total)
            for side in ("lower","upper"):
                if side not in witness or (side=="lower" and p<witness[side][0]) or (side=="upper" and p>witness[side][0]):
                    witness[side] = p, (u,v,total,exact)
    out = {}
    for side,(p,(u,v,total,each)) in witness.items():
        out[side] = {"positive_call_given_presence":format_q(u),"positive_call_given_absence":format_q(v),
                     "joint_paths":{"present":calibration.witness(paths[True],u),"absent":calibration.witness(paths[False],v)},
                     "dated_fit_mass_in_selected_regime":format_q(total),"target_posterior":format_q(p),
                     "climate_posterior":{k:format_q(proxy._bounded(x/total)) for k,x in each.items()}}
    if not possible:
        status = "NO_POSITIVE_FIT_EVIDENCE"
    elif not complete:
        status = "POSITIVE_CONDITIONING_NOT_UNIFORM"
    elif low > Fraction(1,2):
        status = "TARGET_ABOVE_ONE_HALF_ACROSS_CONFIDENCE_SET"
    elif high < Fraction(1,2):
        status = "TARGET_BELOW_ONE_HALF_ACROSS_CONFIDENCE_SET"
    elif witness.get("lower") and witness["lower"][0] < Fraction(1,2) < witness["upper"][0]:
        status = "OPPOSITE_HISTORY_PREFERENCES_WITNESSED"
    else:
        status = "HISTORY_PREFERENCE_UNRESOLVED"
    gaps = None if not witness else {"lower":format_q(proxy._bounded(witness["lower"][0]-low)),
                                      "upper":format_q(proxy._bounded(high-witness["upper"][0]))}
    return {"status":status,"positive_fit_proved_throughout":complete and possible,
            "target_posterior_outer":dates._wire((low,high)) if possible else None,
            "witnesses":out,"extremum_approximation_gap_upper":gaps,"parameter_partition_depth":depth}


def _prepare(request, *, adopted_digest, attachments, extra_families=(), extra_originals=()):
    require(type(request) is bytes and raw_digest(request) == adopted_digest and isinstance(attachments,Mapping),
            "CALIBRATED_FOSSIL_REQUEST")
    q = decode(request,dates.LIMITS)
    proxy._fields(q,("format",*PINS,"regime","target_history","risk"))
    require(q["format"] == REQUEST, "CALIBRATED_FOSSIL_REQUEST")
    dates._id(q["regime"])
    dates._id(q["target_history"])
    seen = set()
    def original(key):
        proxy._digest_ref(key)
        data = attachments.get(key)
        require(type(data) is bytes and 0<len(data)<=dates.LIMITS.bytes and raw_digest(data)==key,"CALIBRATED_FOSSIL_ORIGINAL")
        seen.add(key)
        return data
    def doc(key):
        return decode(original(key),dates.LIMITS)

    target = doc(q["posterior_request"])
    require(type(target) is dict and target.get("target_history") == q["target_history"], "CALIBRATED_FOSSIL_TARGET")
    study = doc(target.get("proxy_request"))
    require(type(study) is dict and type(study.get("observations")) is list and
            all(type(r) is dict and "acquisition" in r for r in study["observations"]), "CALIBRATED_FOSSIL_STUDY")
    chronology = doc(study.get("chronology"))
    require(type(chronology) is dict and type(chronology.get("controls")) is list and
            all(type(r) is dict and "source" in r for r in chronology["controls"]), "CALIBRATED_FOSSIL_CHRONOLOGY")
    keys = [target["proxy_request"],target.get("prior"),study["chronology"],study.get("responses"),study.get("process"),
            chronology.get("model"),chronology.get("calibration"),*(r["source"] for r in chronology["controls"]),
            *(r["acquisition"] for r in study["observations"])]
    material = {k:original(k) for k in keys}
    prior = doc(target["prior"])
    require(type(prior) is dict and type(prior.get("climates")) is dict and type(prior.get("preservation")) is dict and
            q["regime"] in prior["preservation"] and proxy._prob(prior["preservation"][q["regime"]]) > 0,"CALIBRATED_FOSSIL_REGIME")
    cells = []
    def collect(archive, climate, regime, process, event_ages, model, samples, polygon, area, prior_mass):
        if regime == q["regime"]:
            signature = tuple((process.occurrence_probability(u,s,event_ages,model),s["effort"],*s["count"])
                              for u,s in sorted(samples.items()) if s["role"] == "fit")
            require(len(cells) < proxy.MAX_CELLS, "RESOURCE_LIMIT")
            cells.append((archive,climate,polygon,area,prior_mass,signature))

    base = posterior._integrate(original(q["posterior_request"]),q["posterior_request"],material,visit_prior_cell=collect)
    families = {r["family"] for r in study["observations"]} | {e["family"] for e in chronology["events"]}
    families.update(doc(r["source"])["location"]["family"] for r in chronology["controls"])
    bounds,rates,depth,report = calibration.calibrate(q,target,study,original,doc,seen | set(extra_originals),families | set(extra_families))
    return _Prepared(q,target,study,base,prior,cells,bounds,rates,depth,report,seen)


def evaluate(request, *, adopted_digest, attachments):
    prepared = _prepare(request, adopted_digest=adopted_digest, attachments=attachments)
    q, target, study = prepared.request, prepared.posterior_request, prepared.study
    terms = {k:defaultdict(Fraction) for k in prepared.prior["climates"]}
    for _,climate,_,_,weight,signature in prepared.cells:
        terms[climate][signature] = proxy._bounded(terms[climate][signature]+weight)
    comparison = _bounds(terms,q["target_history"],prepared.response_rates,prepared.path_bounds,prepared.response_depth)
    return {"format":"scicert-calibrated-fossil-history-result/1","request":adopted_digest,"originals":sorted(prepared.originals),
            "target_history":q["target_history"],"regime":q["regime"],"chronology":study["chronology"],
            "nominal_fossil_fit_evidence":prepared.nominal["fit_evidence"],"date_fit_prior_mass":prepared.nominal["date_fit_prior_mass"],
            "nominal_fossil_fit_scope":"under all original process regimes and their adopted priors",
            "proxy_request":target["proxy_request"],"calibration":prepared.calibration,**comparison,
            "scope":"conditional posterior given the selected process regime, original history priors, dated constraints and fit counts",
            "calibration_scope":"one simultaneous confidence set for conditional path probabilities among independent pre-preservation reference opportunities",
            "assumptions":"known reference and stage records enclose the true path, and the same joint response applies to the registered taxon, opportunity, method and taphonomic regime across dated deposits",
            "stage_semantics":"preservation and recovery track actual target material, while the final classifier may call a target on any path",
            "heldout_counts_used_for_fit":False,"separate_mechanisms_point_identified":False,"empirical_confirmation_established":False,
            "historical_occurrence_or_transfer_established":False}


def evaluate_source(value,store,request):
    require(type(request) is bytes,"SCIENTIFIC_INDEPENDENT_REQUEST_REQUIRED")
    q = decode(request,dates.LIMITS)
    require(type(q) is dict and all(q.get(k) == value[k+"_digest"] for k in PINS)
            and all(q.get(k) == value[k] for k in ("regime","target_history","risk")),"SCIENTIFIC_CALIBRATED_FOSSIL_TARGET")
    return evaluate(request,adopted_digest=raw_digest(request),attachments=store)
