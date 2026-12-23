"""Compare basin histories and predict retained charge using calibrated fossil counts.

The prior pairs basin mechanisms with a dated archive and climate. One common
fossil response law weights every admissible age/forcing/mechanism cell.
Bounded maturity residuals supply a compatibility indicator, not a density.
The optional trap mass observation scores the forecast after conditioning.
"""
from collections import defaultdict
from collections.abc import Mapping
from fractions import Fraction

from ..core.codec import decode, raw_digest
from ..core.errors import require
from ..numerics.rational import format_q
from . import basin_thermal_history as thermal
from . import calibrated_fossil_history as calibrated
from . import chronology_proxy as proxy
from . import fossil_charge, fossil_history_posterior as posterior
from . import fossil_process_calibration as calibration
from . import joint_chronology as dates
from . import reservoir_charge as charge

REQUEST = "scicert-calibrated-basin-charge-request/1"
LAW = "scicert-basin-histories-given-archive-and-climate/1"
SITE = "scicert-trap-observation-site/1"
OBSERVATION = "scicert-withheld-trap-inventory/1"
PINS = ("calibrated_history","thermal_request","basin_law","receiver")
EVENTS = ("target_basin_history","charge_at_least_threshold","target_history_and_charge")


def _receiver(request, law, doc, raw):
    site = doc(request["receiver"])
    thermal._fields(site, ("format","site","formation","trap","frame","latitude_deg","longitude_deg","measurement_method"))
    require(site["format"] == SITE and site["frame"] == "WGS84" and all(site[k] == request[k] for k in ("formation","trap"))
            and law["receiver"] == request["receiver"], "BASIN_CHARGE_RECEIVER")
    dates._id(site["site"])
    require(-90 <= dates._number(site["latitude_deg"]) <= 90 and -180 <= dates._number(site["longitude_deg"]) <= 180,
            "BASIN_CHARGE_RECEIVER")
    raw(site["measurement_method"])
    key = request["heldout_observation"]
    if key is None:
        return site, None, set()
    obs = doc(key)
    thermal._fields(obs, ("format","receiver","checkpoint","measurement_method","sample","family","partition","unit","interval","upstream"))
    require(obs["format"] == OBSERVATION and obs["partition"] == "heldout" and obs["unit"] == "kg" and
            obs["measurement_method"] == site["measurement_method"] and all(obs[k] == request[k] for k in ("receiver","checkpoint")),
            "BASIN_CHARGE_HELDOUT_TARGET")
    dates._id(obs["sample"])
    dates._id(obs["family"])
    charge._bounded(obs["interval"])
    parents = dates._rows(obs["upstream"], 32)
    for parent in parents:
        raw(parent)
    require(key not in parents and len(set(parents)) == len(parents), "BASIN_CHARGE_HELDOUT_REUSE")
    return site, obs, {key, *parents}


def _mechanisms(law, q, model, thermal_histories, checkpoints, archive_names, climates, doc):
    require(all(law[k] == q[k] for k in ("formation","trap","receiver","thermal_request")), "BASIN_CHARGE_WORLD_BINDING")
    histories = law["histories"]
    require(type(histories) is dict and 2 <= len(histories) <= 24 and q["basin_history"] in histories,
            "BASIN_CHARGE_WORLD_INVENTORY")
    parameters = {}
    models = set()
    for name, definition in histories.items():
        dates._id(name)
        thermal._fields(definition, ("thermal_history","charge_law"))
        thermal_name = dates._id(definition["thermal_history"])
        proxy._digest_ref(definition["charge_law"])
        identity = thermal_name, definition["charge_law"]
        require(thermal_name in thermal_histories and identity not in models, "BASIN_CHARGE_WORLD_INVENTORY")
        models.add(identity)
        parameters[name] = (thermal_histories[thermal_name],
                            charge._charge_parameters(doc(definition["charge_law"]), model, checkpoints, q["formation"], q["trap"]))
    pairings = law["given_archive_and_climate"]
    require(type(pairings) is dict and pairings.keys() == archive_names, "BASIN_CHARGE_PRIOR")
    weights = {}
    for archive, table in pairings.items():
        require(type(table) is dict and table.keys() == climates, "BASIN_CHARGE_PRIOR")
        for climate, row in table.items():
            weights[archive,climate] = posterior._weights(row,histories)
    return parameters, weights


def _physical_cells(cells, weights, mechanisms, ages, checkpoints, fitted, q, routing=None):
    terms = defaultdict(lambda: defaultdict(Fraction))
    threshold = dates._number(q["threshold_kg"])
    visits = 0
    if routing is not None:
        weights = routing.expand(weights)
    for archive, climate, polygon, area, prior, counts in cells:
        for branch, chance in weights[archive,climate].items():
            if not chance:
                continue
            name, frame = branch if routing is not None else (branch, None)
            scenario, parameters = mechanisms[name]
            intercept, slope, error = scenario["operator"]
            pending = [(polygon,area,q["age_refinement_depth"])]
            while pending:
                points, size, depth = pending.pop()
                visits += len(checkpoints) + len(fitted)
                require(visits <= 262144, "RESOURCE_LIMIT")
                ys = [p[1] for p in points]
                domain = min(ys), max(ys)
                possible = certain = True
                cell_parameters = parameters
                if routing is not None:
                    possible, certain, cell_parameters = routing.cell(archive, frame, domain, ages[archive], parameters)
                    if not possible:
                        continue
                path = charge._trajectory(domain, ages[archive], checkpoints, scenario["rates"], *cell_parameters)
                for obs in fitted.values():
                    a,b = path[obs["after_event"]]["converted_fraction"]
                    low,high = obs["band"]
                    possible &= intercept+slope*a <= high+error and intercept+slope*b >= low-error
                    certain &= low-error <= intercept+slope*a and intercept+slope*b <= high+error
                if not possible:
                    continue
                low,high = path[q["checkpoint"]]["retained"]
                charge_state = "yes" if low >= threshold else "no" if high < threshold else "uncertain"
                if depth and (not certain or charge_state == "uncertain"):
                    mid = sum(domain)/2
                    for plane in ((0,1,-mid), (0,-1,mid)):
                        piece = dates._clip(points,plane)
                        piece_area = posterior._area(piece)
                        if piece_area:
                            pending.append((piece,piece_area,depth-1))
                    continue
                category = (name == q["basin_history"], charge_state, certain)
                terms[category][counts] = proxy._bounded(terms[category][counts] + prior*chance*size/area)
    return terms


def _conditional(weights):
    evidence = [Fraction(),Fraction()]
    event = {name:[Fraction() for _ in range(4)] for name in EVENTS}
    for (target, charged, certain), (lo,hi) in weights.items():
        evidence[0] = proxy._bounded(evidence[0] + lo) if certain else evidence[0]
        evidence[1] = proxy._bounded(evidence[1] + hi)
        flags = ((target,target), (charged == "yes",charged != "no"), (target and charged == "yes",target and charged != "no"))
        for key,(always,sometimes) in zip(EVENTS,flags,strict=True):
            bounds = event[key]
            if certain and always:
                bounds[0] = proxy._bounded(bounds[0] + lo)
            if sometimes:
                bounds[1] = proxy._bounded(bounds[1] + hi)
            if certain and not sometimes:
                bounds[2] = proxy._bounded(bounds[2] + lo)
            if not always:
                bounds[3] = proxy._bounded(bounds[3] + hi)
    # Pair numerator and complement on one response box. Definite and
    # possible area bounds account for any unresolved physical threshold.
    ratios = {}
    if evidence[0]:
        for key,(yes_lo,yes_hi,no_lo,no_hi) in event.items():
            lower = yes_lo/(yes_lo+no_hi) if yes_lo+no_hi else 1
            upper = yes_hi/(yes_hi+no_lo) if yes_hi+no_lo else 0
            require(0 <= lower <= upper <= 1, "BASIN_CHARGE_NORMALIZATION")
            ratios[key] = proxy._bounded(Fraction(lower)), proxy._bounded(Fraction(upper))
    return evidence, ratios


def _forecast(terms, rates, paths, depth):
    masses = calibrated._mass_function(terms)
    envelope = {k:[Fraction(1),Fraction()] for k in EVENTS}
    normalizer = [Fraction(1), Fraction()]
    for s,f in calibrated._response_boxes(rates,depth):
        evidence, ratios = _conditional(masses(s,f))
        normalizer[0] = min(normalizer[0],evidence[0])
        normalizer[1] = max(normalizer[1],evidence[1])
        for k,(lo,hi) in ratios.items():
            envelope[k] = [min(envelope[k][0],lo), max(envelope[k][1],hi)]
    status = ("CONDITIONAL_FORECAST_ENCLOSED" if normalizer[0] else
              "NO_FIT_EVIDENCE" if not normalizer[1] else "POSITIVE_CONDITIONING_NOT_UNIFORM")
    fixed = []
    for s,f in sorted({(rates[True][0],rates[False][1]),(rates[True][1],rates[False][0])}):
        evidence, ratios = _conditional(masses((s,s),(f,f)))
        fixed.append({"positive_call_given_presence":format_q(s),"positive_call_given_absence":format_q(f),
                      "joint_response_paths":{"present":calibration.witness(paths[True],s),"absent":calibration.witness(paths[False],f)},
                      "fit_mass_outer":dates._wire(evidence),"posterior_outer":{k:dates._wire(v) for k,v in ratios.items()} or None})
    return status, dates._wire(normalizer), ({k:dates._wire(v) for k,v in envelope.items()} if normalizer[0] else None), fixed


def _score(reading, threshold, forecast):
    if reading is None:
        return None
    low, high = charge._bounded(reading["interval"])
    outcomes = [1] if low >= threshold else [0] if high < threshold else [0,1]
    bounds = None
    if forecast is not None:
        lo,hi = map(Fraction,forecast["charge_at_least_threshold"])
        scores = [(lo**2,hi**2) if label == 0 else ((1-hi)**2,(1-lo)**2) for label in outcomes]
        bounds = dates._wire((min(s[0] for s in scores),max(s[1] for s in scores)))
    return {"sample":reading["sample"],"family":reading["family"],"possible_binary_outcomes":outcomes,"brier_loss_outer":bounds}


def evaluate(request, *, adopted_digest, attachments):
    return _evaluate(request, adopted_digest=adopted_digest, attachments=attachments)


def _evaluate(request, *, adopted_digest, attachments, route_builder=None):
    require(type(request) is bytes and raw_digest(request) == adopted_digest and isinstance(attachments,Mapping), "BASIN_CHARGE_REQUEST")
    q = decode(request,dates.LIMITS)
    thermal._fields(q, ("format",*PINS,"formation","trap","checkpoint","basin_history","threshold_kg","risk","age_refinement_depth","heldout_observation"))
    require(q["format"] == REQUEST and type(q["age_refinement_depth"]) is int and 0 <= q["age_refinement_depth"] <= 12 and
            dates._number(q["threshold_kg"]) >= 0 and 0 < proxy._prob(q["risk"]) < 1, "BASIN_CHARGE_REQUEST")
    for k in ("formation","trap","checkpoint","basin_history"):
        dates._id(q[k])
    used = set()
    def raw(key):
        proxy._digest_ref(key)
        data = attachments.get(key)
        require(type(data) is bytes and 0 < len(data) <= dates.LIMITS.bytes and raw_digest(data) == key, "BASIN_CHARGE_ORIGINAL")
        used.add(key)
        return data
    def doc(key):
        return decode(raw(key),dates.LIMITS)

    law = doc(q["basin_law"])
    thermal._fields(law, ("format","formation","trap","receiver","thermal_request","proxy_request","histories","given_archive_and_climate"))
    require(law["format"] == LAW, "BASIN_CHARGE_WORLD_BINDING")
    ask = doc(q["thermal_request"])
    thermal._fields(ask, ("format","request_id","formation","chronology","checkpoints_oldest_first","model","observations"))
    dated = doc(ask["chronology"])
    require(type(dated) is dict and type(dated.get("controls")) is list and type(ask["observations"]) is list and
            all(type(r) is dict and "source" in r for r in dated["controls"] + ask["observations"]), "BASIN_CHARGE_THERMAL")
    keys = [ask["chronology"],ask["model"],dated.get("model"),dated.get("calibration"),
            *(r["source"] for r in dated["controls"] + ask["observations"])]
    thermal.evaluate_basin_thermal_history(raw(q["thermal_request"]),adopted_digest=q["thermal_request"],attachments={k:raw(k) for k in keys})
    checkpoints = ask["checkpoints_oldest_first"]
    require(ask["formation"] == q["formation"] and q["checkpoint"] in checkpoints[1:], "BASIN_CHARGE_WORLD_BINDING")
    model = doc(ask["model"])
    _, histories = thermal._scenarios(model,checkpoints)
    _, sections = dates._model(doc(dated["model"]))
    events = {e["id"]:dates._location(e) for e in dated["events"]}
    ages = {name:{k:dates._age(events[k],sec) for k in checkpoints} for name,sec in sections.items()}
    samples = thermal._measurements(ask["observations"],doc,q["formation"],model["observable"],checkpoints[1:])
    fitted = thermal._measured_rows(samples,"fit")
    fossil = doc(q["calibrated_history"])
    require(type(fossil) is dict and fossil.get("risk") == q["risk"], "BASIN_CHARGE_CALIBRATION")
    post = doc(fossil.get("posterior_request"))
    require(type(post) is dict and post.get("proxy_request") == law["proxy_request"], "BASIN_CHARGE_WORLD_BINDING")
    study = doc(law["proxy_request"])
    require(type(study) is dict and study.get("chronology") == ask["chronology"], "BASIN_CHARGE_SHARED_CHRONOLOGY")
    climates = proxy._parse_model(doc(study.get("responses")))
    observed,_ = proxy._observations(study.get("observations"),doc,events)
    processes = proxy._parse_process(doc(study.get("process")), observed, events)
    fossil_charge._partition_check(study,dated,ask,events,processes,doc)
    parameters, weights = _mechanisms(law,q,model,histories,checkpoints,sections.keys(),climates.keys(),doc)
    families = {s["family"] for s in samples.values()}
    historic_families = families | {s["family"] for s in study["observations"]} | {e["family"] for e in events.values()}
    historic_families.update(doc(r["source"])["location"]["family"] for r in dated["controls"])
    fit_inputs = used.copy()
    site, reading, held_sources = _receiver(q,law,doc,raw)
    if reading is not None:
        require(reading["family"] not in historic_families and held_sources.isdisjoint(fit_inputs | {q["receiver"],reading["measurement_method"]}),
                "BASIN_CHARGE_HELDOUT_REUSE")
        families.add(reading["family"])
    routing = None
    if route_builder is not None:
        routing = route_builder(q, law, site, study, processes, sections, events, checkpoints, historic_families | families,
                                used.copy(), raw, doc)
        require(held_sources.isdisjoint(routing.fit_inputs), "BASIN_CHARGE_HELDOUT_REUSE")
        families.update(routing.families)
    prepared = calibrated._prepare(raw(q["calibrated_history"]),adopted_digest=q["calibrated_history"],attachments=attachments,
                                   extra_families=families,extra_originals=used)
    require(held_sources.isdisjoint(prepared.originals), "BASIN_CHARGE_HELDOUT_REUSE")
    if routing is not None:
        require(routing.measurement_roots.isdisjoint(prepared.originals | held_sources), "TECTONIC_MEASUREMENT_REUSE")
    used.update(prepared.originals)
    terms = _physical_cells(prepared.cells,weights,parameters,ages,checkpoints,fitted,q,routing)
    status,mass,forecast,fixed = _forecast(terms,prepared.response_rates,prepared.path_bounds,prepared.response_depth)
    return {"format":"scicert-calibrated-basin-charge-result/1","request":adopted_digest,"originals":sorted(used),"status":status,
            **({"tectonic_conditioning":routing.report()} if routing is not None else {}),
            **{k:q[k] for k in (*PINS,"formation","trap","checkpoint","basin_history","threshold_kg","risk","heldout_observation")},
            "shared_chronology":ask["chronology"],"calibrated_taxon":prepared.calibration["taxon"],"calibration_regime":fossil["regime"],
            "conditioning_mass_outer":mass,"posterior_outer":forecast,"fixed_response_law_forecasts":fixed,
            "receiver_location":{k:site[k] for k in ("site","frame","latitude_deg","longitude_deg")},
            "fit_maturity_samples":sorted(fitted),"maturity_samples_excluded_from_fit":sorted(set(samples)-set(fitted)),
            "ignored_missingness_model":"missing fossil counts and maturity readings carry no likelihood factor", "heldout_scoring":_score(reading,dates._number(q["threshold_kg"]),forecast),
            "conditioning":"dated fit support, selected taphonomic regime, registered fossil counts and bounded fit maturity residuals",
            "sampling_premises":"independent pre-preservation reference opportunities and transfer of their joint response to these fossil deposits",
            "physical_scope":"registered local burial, heating, migration, capture and trap-capacity laws with no feedback from charge to source observations",
            "confidence_scope":"one simultaneous calibration event across all compared basin histories and probabilities",
            "weight_scope":"registered discrete history weights and a uniform continuous age-depth prior; stage-parameter intervals have no added probability law",
            "cross_request_selection_risk_controlled":False,
            "heldout_measurement_used_to_fit":False,"prospective_custody_established":False,
            "spatial_migration_field_established":False,"geographic_separation_from_fit_sites_established":False,"reservoir_presence_established":False,"production_established":False}


def evaluate_source(value, store, request):
    require(type(request) is bytes, "SCIENTIFIC_INDEPENDENT_REQUEST_REQUIRED")
    q = decode(request,dates.LIMITS)
    require(type(q) is dict and all(q.get(k) == value[k+"_digest"] for k in PINS)
            and all(q.get(k) == value[k] for k in ("formation","trap","checkpoint","basin_history","risk"))
            and q.get("threshold_kg") == value["threshold"] and value["target_unit"] == "kg", "SCIENTIFIC_CALIBRATED_BASIN_TARGET")
    return evaluate(request,adopted_digest=raw_digest(request),attachments=store)
