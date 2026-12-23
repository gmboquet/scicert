"""Historical inference for joint fossil assemblages on a common dated archive."""
from bisect import bisect_right
from collections.abc import Mapping
from fractions import Fraction

from ..core.codec import decode, raw_digest
from ..core.errors import require
from ..numerics.rational import format_q
from . import assemblage_assay as assay, chronology_proxy as proxy, fossil_history_posterior as posterior, joint_chronology as dates

REQUEST = "scicert-calibrated-fossil-assemblage-history/1"
HISTORIES = "scicert-dated-fossil-assemblage-histories/1"
OBSERVATIONS = "scicert-fossil-assemblage-opportunities/1"
ACQUISITION = "scicert-historical-fossil-assemblage-acquisition/1"
PINS = ("chronology","histories","assay","observations","calibration_plan","calibration_register")


def _histories(q, doc, taxa, kernel, archives):
    proxy._fields(doc, ("format","chronology","axis","taxa","archive_prior","history_prior","histories"))
    require(doc["format"] == HISTORIES and doc["chronology"] == q["chronology"] and doc["taxa"] == list(taxa)
            and doc["axis"] == "calendar-year-BP1950", "ASSEMBLAGE_HISTORY_FRAME")
    models = {}
    for row in dates._rows(doc["histories"],12,2):
        proxy._fields(row, ("id","age_edges","assemblage_distributions"))
        name = dates._id(row["id"])
        edges = tuple(dates._number(x) for x in dates._rows(row["age_edges"],32,2))
        bins = []
        for distribution in dates._rows(row["assemblage_distributions"],31):
            probs = {}
            for atom in dates._rows(distribution,len(kernel)):
                proxy._fields(atom, ("true_taxa","probability"))
                t = assay.mask(atom["true_taxa"],taxa)
                require(t in kernel and t not in probs, "ASSEMBLAGE_HISTORY_SUPPORT")
                probs[t] = proxy._prob(atom["probability"])
            require(sum(probs.values()) == 1, "ASSEMBLAGE_HISTORY_MASS")
            bins.append(probs)
        require(name not in models and len(bins)+1 == len(edges) and all(a<b for a,b in zip(edges,edges[1:])),
                "ASSEMBLAGE_HISTORY_BINS")
        models[name] = edges,bins
    require(q["target_history"] in models, "ASSEMBLAGE_HISTORY_TARGET")
    return models,posterior._weights(doc["archive_prior"],archives),posterior._weights(doc["history_prior"],models)


def _observations(q, protocol, taxa, events, forbidden, doc, original):
    inventory = doc(q["observations"])
    proxy._fields(inventory, ("format","chronology","assay","records"))
    require(inventory["format"] == OBSERVATIONS and all(inventory[k] == q[k] for k in ("assay","chronology")),
            "ASSEMBLAGE_OBSERVATION_REGISTER")
    occupied,families = set(forbidden),set()
    rows = {}
    for spec in dates._rows(inventory["records"],64):
        proxy._fields(spec, ("source","sample","family","event","role"))
        reading = doc(spec["source"])
        proxy._fields(reading, ("format","assay","method","opportunity","association","sample","family","event","effort","calls","genealogy"))
        proxy._digest_ref(reading["genealogy"])
        event, family, sample = (dates._id(spec[k]) for k in ("event","family","sample"))
        require(reading["format"] == ACQUISITION and reading["assay"] == q["assay"] and
                reading["method"] == protocol["methods"]["classification"] and reading["opportunity"] == protocol["opportunity"] and
                reading["association"] == "in-situ-at-deposition" and event in events and all(spec[k] == reading[k] for k in ("event","family","sample"))
                and type(reading["effort"]) is int and reading["effort"] == 1, "ASSEMBLAGE_OBSERVATION_SUPPORT")
        require(spec["role"] in ("fit","withheld","tuned") and sample not in rows and family not in families and
                spec["source"] != reading["genealogy"] and occupied.isdisjoint([spec["source"],reading["genealogy"]]),
                "ASSEMBLAGE_OBSERVATION_REUSE")
        original(reading["genealogy"])
        occupied.update([spec["source"],reading["genealogy"]])
        families.add(family)
        rows[sample] = event,assay.calls(reading["calls"],taxa,coarsened=True),spec["role"]
    require(any(role == "fit" for _,_,role in rows.values()), "ASSEMBLAGE_FIT_REGISTER")
    return rows,families


def _times_linear(coefficients, left, right):
    """Product with a linear factor whose endpoint values are left and right."""
    degree = len(coefficients)
    out = [Fraction()] * (degree+1)
    for k,v in enumerate(coefficients):
        out[k] += v*left*(degree-k)/degree
        out[k+1] += v*right*(k+1)/degree
    return [proxy._bounded(v) for v in out]


LIKELIHOOD = "scicert-joint-assemblage-likelihood/0.1"


def observation_endpoints(kernel, observation):
    """Existing whole-path observation semantics at the two assay endmembers."""
    return {t:tuple(sum(p[i] for (_,_,calls),p in paths.items() if assay.matches(calls,observation))
                    for i in (0,1)) for t,paths in kernel.items()}


def mixture_rate(endpoints, theta):
    lower,upper = endpoints
    return lower+(upper-lower)*theta


def evaluate_bounded_likelihood(value):
    """Evaluate one calibrated joint observation for exactly two fixed histories.

    This is the host-side expected value for the owned original-byte Lean replay.
    The inline assay is checked by the same assay parser and path matcher as the
    full history evaluator. Calibration supplies only a feasible shared-fraction
    interval here; its reference records and statistical bounds are not recomputed.
    """
    proxy._fields(value, ("format","assay","history_source","observation","histories",
                          "shared_fraction","calibration"))
    require(value["format"] == LIKELIHOOD, "ASSEMBLAGE_LIKELIHOOD_FORMAT")
    taxa,kernel = assay.law(value["assay"],proxy._digest_ref)
    require(len(taxa) == 2, "ASSEMBLAGE_LIKELIHOOD_TAXA")
    history_source = proxy._digest_ref(value["history_source"])
    calibration = value["calibration"]
    proxy._fields(calibration, ("plan","register","mixture_interval","reference_families"))
    plan,register = (proxy._digest_ref(calibration[k]) for k in ("plan","register"))
    ends = tuple(proxy._prob(v) for v in dates._rows(calibration["mixture_interval"],2,2))
    require(ends[0] <= ends[1], "ASSEMBLAGE_CALIBRATION_INTERVAL")
    reference_families = [dates._id(v) for v in dates._rows(calibration["reference_families"],64)]
    require(len(reference_families) == len(set(reference_families)), "ASSEMBLAGE_REFERENCE_FAMILIES")
    theta = proxy._prob(value["shared_fraction"])
    require(ends[0] <= theta <= ends[1], "ASSEMBLAGE_CALIBRATED_FRACTION")
    observation = value["observation"]
    proxy._fields(observation, ("source","genealogy","sample","family","event","calls"))
    source,genealogy = (proxy._digest_ref(observation[k]) for k in ("source","genealogy"))
    sample,family,event = (dates._id(observation[k]) for k in ("sample","family","event"))
    observed = assay.calls(observation["calls"],taxa,coarsened=True)
    sources = [value["assay"]["opportunity"],*value["assay"]["methods"].values(),
               history_source,source,genealogy,plan,register]
    require(len(sources) == len(set(sources)) and family not in reference_families,
            "ASSEMBLAGE_LIKELIHOOD_SOURCE_REUSE")
    models = []
    for row in dates._rows(value["histories"],2,2):
        proxy._fields(row, ("id","prior","distribution"))
        name = dates._id(row["id"])
        distribution = {}
        for atom in dates._rows(row["distribution"],len(kernel),1):
            proxy._fields(atom, ("true_taxa","probability"))
            truth = assay.mask(atom["true_taxa"],taxa)
            require(truth in kernel and truth not in distribution, "ASSEMBLAGE_LIKELIHOOD_SUPPORT")
            distribution[truth] = proxy._prob(atom["probability"])
        require(sum(distribution.values()) == 1, "ASSEMBLAGE_LIKELIHOOD_MASS")
        models.append((name,proxy._prob(row["prior"]),distribution))
    require(len({name for name,_,_ in models}) == 2 and
            sum(prior for _,prior,_ in models) == 1, "ASSEMBLAGE_LIKELIHOOD_PRIOR")
    endpoints = observation_endpoints(kernel,observed)
    results = []
    for name,prior,distribution in models:
        likelihood = sum(p*mixture_rate(endpoints[t],theta) for t,p in distribution.items())
        results.append({"id":name,"prior":format_q(prior),"likelihood":format_q(likelihood),
                        "unnormalized_mass":format_q(prior*likelihood)})
    total = sum(Fraction(row["unnormalized_mass"]) for row in results)
    require(total > 0, "ASSEMBLAGE_LIKELIHOOD_ZERO_CONDITIONING")
    for row in results:
        row["posterior"] = format_q(Fraction(row["unnormalized_mass"])/total)
    return {"taxa":list(taxa),"observation":{"sample":sample,"family":family,"event":event,
            "calls":dict(zip(taxa,observed,strict=True))},"shared_fraction":format_q(theta),
            "conditioning_mass":format_q(total),"histories":results}


def replay_native_bounded_likelihood(packet, *, installation, proof_source=None, budget=None):
    """Replay the bounded likelihood and its two-history consumer in owned Lean."""
    from ..core.assemblage_likelihood_kernel import replay_assemblage_likelihood
    return replay_assemblage_likelihood(packet,installation,proof_source=proof_source,budget=budget)


def _integrate(models, archive_prior, history_prior, histories, sections, events, rows, kernel, span, rectangle):
    fit = [(event,calls) for event,calls,role in rows.values() if role == "fit"]
    totals = {history:[Fraction()]*(len(fit)+1) for history in models}
    # Within an opportunity, sum whole paths that agree with every reported taxon.
    endpoint_rates = {}
    for _,observation in fit:
        if observation not in endpoint_rates:
            endpoint_rates[observation] = observation_endpoints(kernel,observation)
    seen = 0
    for archive,support in histories.items():
        if not archive_prior[archive]:
            continue
        ages = {e:dates._age(events[e],sections[archive]) for e,_ in fit}
        for cell in support["fit_support"]:
            for y,area,_ in posterior._strata(cell,ages,models,{}):
                event_ages = {e:dates._at_y(line,y) for e,line in ages.items()}
                for name,(edges,bins) in models.items():
                    if not history_prior[name]:
                        continue
                    mass = [proxy._bounded(archive_prior[archive]*history_prior[name]*area/rectangle)]
                    for event,obs in fit:
                        distribution = bins[min(len(bins)-1,bisect_right(edges,event_ages[event])-1)]
                        seen += len(mass) + len(distribution)
                        require(seen <= 4_000_000, "RESOURCE_LIMIT")
                        end = [sum(p*endpoint_rates[obs][t][i] for t,p in distribution.items()) for i in (0,1)]
                        mass = _times_linear(mass,*(end[0]+(end[1]-end[0])*f for f in span))
                    totals[name] = [proxy._bounded(a+b) for a,b in zip(totals[name],mass,strict=True)]
    return totals


def _bisect(values):
    left,right = [values[0]],[values[-1]]
    while len(values)>1:
        values = [proxy._bounded((x+y)/2) for x,y in zip(values,values[1:])]
        left.append(values[0])
        right.append(values[-1])
    return left,list(reversed(right))


def _posterior(totals, span, target, depth, taxa, kernel):
    outer, witnesses = {},{}
    initial = [sum(col) for col in zip(*totals.values(),strict=True)]
    positive = bool(initial[0] and initial[-1])
    mass_range = [Fraction(1),Fraction()]
    pending = [(span,totals,depth)]
    work = 0
    while pending:
        (lo,hi), by_history, n = pending.pop()
        total = [sum(col) for col in zip(*by_history.values(),strict=True)]
        if not any(total):
            mass_range[0] = 0
            continue
        bounds = {name:(min(x/z for x,z in zip(row,total,strict=True) if z),
                        max(x/z for x,z in zip(row,total,strict=True) if z)) for name,row in by_history.items()}
        # A ratio of nonnegative Bernstein polynomials is bounded by paired
        # coefficient ratios, including when some shared denominator coefficients vanish.
        need_split = n and lo < hi and any(a != b for a,b in bounds.values())
        work += len(total)**2*len(bounds)
        require(work <= 4_000_000, "RESOURCE_LIMIT")
        halves = {name:_bisect(row) for name,row in by_history.items()}
        mid = (lo+hi)/2
        if need_split:
            for side,interval in enumerate(((lo,mid),(mid,hi))):
                pending.append((interval,{k:v[side] for k,v in halves.items()},n-1))
            continue
        mass_range = [min(mass_range[0],min(total)),max(mass_range[1],max(total))]
        for name,(low,high) in bounds.items():
            a,b = outer.get(name,(1,0))
            outer[name] = min(a,low),max(b,high)
        for theta,selected in ((lo,{k:v[0] for k,v in by_history.items()}),
                               (mid,{k:v[0][-1] for k,v in halves.items()}),
                               (hi,{k:v[-1] for k,v in by_history.items()})):
            evidence = sum(selected.values())
            if evidence:
                p = proxy._bounded(selected[target]/evidence)
                for side in ("lower","upper"):
                    if side not in witnesses or (p < witnesses[side][0] if side == "lower" else p > witnesses[side][0]):
                        witnesses[side] = p,theta,evidence,selected
    preference = None
    if outer:
        lower,upper = outer[target]
        half = Fraction(1,2)
        if lower > half or upper < half:
            preference = "TARGET_ABOVE_ONE_HALF" if lower > half else "TARGET_BELOW_ONE_HALF"
        elif lower == upper == half:
            preference = "TARGET_EQUALS_ONE_HALF"
        elif witnesses["lower"][0] < half < witnesses["upper"][0]:
            preference = "OPPOSITE_PREFERENCES_AT_FEASIBLE_RESPONSES"
        else:
            preference = "PREFERENCE_UNRESOLVED"
    return {"status":"NO_POSITIVE_FIT_MASS" if not outer else "CONDITIONAL" if positive else "POSITIVE_CONDITIONING_NOT_UNIFORM",
            "positive_fit_throughout_confidence_set":positive,"conditioning_mass_outer":dates._wire(mass_range),
            "posterior_outer_given_positive_fit":{k:dates._wire(v) for k,v in outer.items()} or None,
            "target_vs_complement_given_positive_fit":preference,
            "feasible_witnesses":{side:{"shared_fraction":format_q(theta),"fit_mass":format_q(evidence),"target_posterior":format_q(p),
                        "posterior":{k:format_q(v/evidence) for k,v in selected.items()},"joint_assay":assay.realization(taxa,kernel,theta)}
                        for side,(p,theta,evidence,selected) in witnesses.items()}}


def evaluate(request, *, adopted_digest, attachments):
    require(type(request) is bytes and raw_digest(request) == adopted_digest and isinstance(attachments,Mapping), "ASSEMBLAGE_REQUEST")
    q = decode(request,dates.LIMITS)
    proxy._fields(q, ("format",*PINS,"regime","target_history","risk","refinement_depth"))
    require(q["format"] == REQUEST and type(q["refinement_depth"]) is int and 0 <= q["refinement_depth"] <= 12 and
            0 < proxy._prob(q["risk"]) < 1, "ASSEMBLAGE_REQUEST")
    dates._id(q["target_history"])
    used = set()
    def original(key):
        proxy._digest_ref(key)
        raw = attachments.get(key)
        require(type(raw) is bytes and 0 < len(raw) <= dates.LIMITS.bytes and raw_digest(raw) == key, "ASSEMBLAGE_ORIGINAL")
        used.add(key)
        return raw
    def doc(key):
        return decode(original(key),dates.LIMITS)

    dated,sections,events = proxy._chronology(original,original(q["chronology"]))
    chronology = doc(q["chronology"])
    cal,sediment = doc(chronology["calibration"]),doc(chronology["model"])
    x0,x1 = map(Fraction,(cal["knots"][0],cal["knots"][-1]))
    y0,y1 = map(Fraction,sediment["parameter_range"])
    rectangle = (x1-x0)*(y1-y0)
    require(rectangle > 0, "ASSEMBLAGE_CONTINUOUS_PRIOR")
    date_families = {doc(r["source"])["location"]["family"] for r in chronology["controls"]}
    protocol = doc(q["assay"])
    taxa,kernel = assay.law(protocol,original)
    require(q["regime"] == protocol["regime"], "ASSEMBLAGE_REGIME")
    models,archives,histories = _histories(q,doc(q["histories"]),taxa,kernel,sections)
    rows,families = _observations(q,protocol,taxa,events,used.copy(),doc,original)
    require(families.isdisjoint(date_families), "ASSEMBLAGE_DATE_FAMILY_REUSE")
    calibration_families = families | date_families | {e["family"] for e in events.values()}
    span,calibration = assay.calibrate(q,protocol,taxa,kernel,original,doc,used.copy(),calibration_families)
    if span is not None:
        totals = _integrate(models,archives,histories,dated["histories"],sections,events,rows,kernel,span,rectangle)
        result = _posterior(totals,span,q["target_history"],q["refinement_depth"],taxa,kernel)
    else:
        result = {"status":"NO_COMPATIBLE_CALIBRATED_RESPONSE","posterior_outer_given_positive_fit":None,"feasible_witnesses":{},
                  "positive_fit_throughout_confidence_set":False,"conditioning_mass_outer":None,"target_vs_complement_given_positive_fit":None}
    return {"format":"scicert-calibrated-fossil-assemblage-history-result/1","request":adopted_digest,"originals":sorted(used),
            **{k:q[k] for k in (*PINS,"regime","target_history","risk")},"taxa":list(taxa),
            "endmembers":protocol["endmembers"],"calibration_result":calibration,
            "response_projections_under_shared_fraction":assay.projected_response(taxa,kernel,span),"historical_opportunities":{
                sample:{"event":event,"role":role,"calls":dict(zip(taxa,calls,strict=True))} for sample,(event,calls,role) in rows.items()},
            **result,"age_prior":"uniform on the common continuous calibration and deposition rectangle, conditional on original fit date bands",
            "response_scope":"one shared mixture fraction in the adopted two-endmember joint response family, independent draws across opportunity families",
            "calibration_premises":"fixed endmembers, independent reference units sampled within true assemblage, process-matched blanks and transfer from reference to deposits",
            "missingness_premise":"unknown fields coarsen the observed event ignorably. An instrument failure to report is a modeled categorical outcome",
            "cross_request_selection_risk_controlled":False,
            "heldout_observations_used_to_fit":False,"field_transfer_established":False,"physical_confirmation_established":False}


def evaluate_source(value,store,request):
    require(type(request) is bytes,"SCIENTIFIC_INDEPENDENT_REQUEST_REQUIRED")
    q = decode(request,dates.LIMITS)
    require(type(q) is dict and all(q.get(k) == value[k+"_digest"] for k in PINS) and
            all(q.get(k) == value[k] for k in ("regime","target_history","risk")), "SCIENTIFIC_ASSEMBLAGE_TARGET")
    return evaluate(request,adopted_digest=raw_digest(request),attachments=store)
