"""Integrate dated fossil-count evidence over a shared continuous age-depth chronology.

The prior on calibration and deposition is uniform on their original rectangle.
Date-band observations are a deterministic interval filter, not a fitted date
density. The fossil-count likelihood is constant between response breakpoints.
Exact polygon areas therefore integrate these two continuous variables without
sampling. A normalized posterior requires positive fit evidence.
"""
from collections.abc import Mapping
from fractions import Fraction
from functools import lru_cache

from ..core.codec import decode, raw_digest
from ..core.errors import require
from ..numerics.rational import format_q
from . import chronology_proxy as proxy
from . import fossil_origin
from . import joint_chronology as dates

REQUEST = "scicert-continuous-fossil-posterior-request/1"
ORDER_REQUEST = "scicert-continuous-fossil-posterior-request/2"
PRIOR = "scicert-independent-fossil-history-prior/1"
RESULT = "scicert-continuous-fossil-posterior/1"
LAW = "uniform-calibration-and-deposition/dated-band-indicator/independent-discrete-priors/v1"


def _weights(raw, names):
    require(type(raw) is dict and set(raw) == set(names), "FOSSIL_POSTERIOR_PRIOR_INVENTORY")
    values = {name: proxy._prob(weight) for name, weight in raw.items()}
    require(sum(values.values()) == 1, "FOSSIL_POSTERIOR_PRIOR_MASS")
    return values


def _area(vertices):
    if len(vertices) < 3:
        return Fraction(0)
    twice = sum(a*d-b*c for (a,b),(c,d) in zip(vertices, vertices[1:]+vertices[:1]))
    return proxy._bounded(abs(twice)/2)


def _strata(cell, ages, models, contrasts):
    poly = [tuple(map(Fraction, p)) for p in cell["vertices"]]
    if not _area(poly):
        return
    low, high = min(p[1] for p in poly), max(p[1] for p in poly)
    cuts = {low, high}
    for a, b in ages.values():
        for edges, _ in models.values():
            ends = [a + b*y for y in (low, high)]
            require(min(ends) >= edges[0] and max(ends) <= edges[-1], "CHRONOLOGY_PROXY_CLIMATE_EXTRAPOLATION")
            if b:
                cuts.update(y for edge in edges[1:-1] if low < (y := (edge-a)/b) < high)
    for intercept, slope in contrasts.values():
        if slope and low < (crossing := -intercept/slope) < high:
            cuts.add(crossing)
    edges = sorted(cuts)
    for lower, upper in zip(edges, edges[1:]):
        piece = dates._clip(dates._clip(poly, (0, 1, -lower)), (0, -1, upper))
        measure = _area(piece)
        if measure:
            yield (lower+upper)/2, measure, piece


def _ratio(numerator, denominator):
    return format_q(proxy._bounded(numerator/denominator)) if denominator else None


def evaluate_fossil_history_posterior(request: bytes, *, adopted_digest: str, attachments: Mapping[str, bytes]):
    """Return posterior climate weights after fit, and prospective held-out count probabilities."""
    return _integrate(request, adopted_digest, attachments)


def _integrate(request, adopted_digest, attachments, *, visit_fitted_cell=None, visit_process_cell=None, visit_prior_cell=None):
    """Optional scientific consumer receives each polygon and its climate-specific fit mass."""
    require(type(request) is bytes and raw_digest(request) == adopted_digest, "FOSSIL_POSTERIOR_REQUEST_PIN")
    q = decode(request, dates.LIMITS)
    require(type(q) is dict and q.get("format") in (REQUEST, ORDER_REQUEST)
            and isinstance(attachments, Mapping), "FOSSIL_POSTERIOR_REQUEST")
    ordered = q["format"] == ORDER_REQUEST
    fields = {"format","request_id","prior","proxy_request","target_history"}
    proxy._fields(q, fields | {"order_contrasts"} if ordered else fields)
    dates._id(q["request_id"])
    used = set()

    def original(key):
        proxy._digest_ref(key)
        raw = attachments.get(key)
        require(type(raw) is bytes and len(raw) <= dates.LIMITS.bytes and raw_digest(raw) == key, "FOSSIL_POSTERIOR_ORIGINAL")
        used.add(key)
        return raw

    def document(key):
        return decode(original(key), dates.LIMITS)

    study = document(q["proxy_request"])
    proxy._fields(study, ("format","request_id","chronology","chronology_support","responses","process","observations","comparison"))
    require(study["format"] == proxy.REQUEST and study["chronology_support"] == "fit", "FOSSIL_POSTERIOR_FIT_CHRONOLOGY")
    dates._id(study["request_id"])
    chron_raw = original(study["chronology"])
    dated, sections, events = proxy._chronology(original, chron_raw)
    cal = document(dated["calibration"])
    model = document(dated["model"])
    x0, x1 = map(Fraction, (cal["knots"][0], cal["knots"][-1]))
    y0, y1 = map(Fraction, model["parameter_range"])
    rectangle = (x1-x0)*(y1-y0)
    require(rectangle > 0, "FOSSIL_POSTERIOR_CONTINUOUS_PRIOR_SUPPORT")
    climates = proxy._parse_model(document(study["responses"]))
    compare = study["comparison"]
    require(type(compare) is list and len(compare) == 2 and all(type(k) is str and k in climates for k in compare)
            and compare[0] != compare[1] and type(q["target_history"]) is str and q["target_history"] in climates,
            "FOSSIL_POSTERIOR_TARGET")
    samples, _ = proxy._observations(study["observations"], document, events)
    process_record = document(study["process"])
    regimes = proxy._parse_process(process_record, samples, events)
    contrasts = {}
    if ordered:
        registered = {r["id"]: r for r in decode(chron_raw, dates.LIMITS)["contrasts"]}
        requested = dates._rows(q["order_contrasts"], 32)
        require(all(type(name) is str and name in registered for name in requested)
                and len(set(requested)) == len(requested), "FOSSIL_POSTERIOR_CONTRAST")
        contrasts = {name: registered[name] for name in requested}
    prior = document(q["prior"])
    proxy._fields(prior, ("format","law","chronologies","climates","preservation"))
    require(prior["format"] == PRIOR and prior["law"] == LAW, "FOSSIL_POSTERIOR_PRIOR")
    chron_prior = _weights(prior["chronologies"], sections)
    climate_prior = _weights(prior["climates"], climates)
    process_prior = _weights(prior["preservation"], regimes)
    require(set(attachments) == used, "FOSSIL_POSTERIOR_ATTACHMENT_INVENTORY")

    counted_units = {unit: sample for unit, sample in samples.items() if sample["role"] != "tuned" and sample["count"] is not None}
    counts = counted_units.values()
    # Distinct families are conditionally independent in the source law.
    # Within a family only marginal probabilities are known.
    require(len({s["family"] for s in counts}) == len(counts), "FOSSIL_POSTERIOR_UNSPECIFIED_WITHIN_FAMILY_LAW")
    require(any(s["role"] == "fit" for s in counts), "FOSSIL_POSTERIOR_NO_FIT_COUNTS")
    dated_roles = dated["declared_source_families_by_role"]
    family_scope = fossil_origin.family_overlap(samples, regimes, events, dated_roles["fit"] + dated_roles["tuned"])
    holdout_blocked = bool(family_scope["shared_fit_or_tuned_heldout_families"]
                           or family_scope["shared_fit_or_tuned_heldout_horizons"])
    likelihood_units = {unit: sample for unit, sample in counted_units.items()
                        if sample["role"] == "fit" or not holdout_blocked}
    heldout = any(sample["role"] == "heldout" for sample in likelihood_units.values())
    fit = dict.fromkeys(climates, Fraction())
    joint = fit.copy()
    archive_mass = dict.fromkeys(sections, Fraction())
    process_mass = dict.fromkeys(regimes, Fraction())
    dated_mass = Fraction()
    evaluated = 0
    order_mass = {name: dict.fromkeys(("left_earlier","same_age","right_earlier"), Fraction()) for name in contrasts}

    @lru_cache(maxsize=4096)
    def likelihood(n, lo, hi, p):
        if lo == 0 and hi == n:
            return Fraction(1)
        require(n*p.denominator.bit_length() <= proxy.MAX_SCORE_BITS, "RESOURCE_LIMIT")
        return proxy._bounded(sum(proxy._binomial_registered_pmf(n, p, 0)[lo:hi+1]))

    work_per_regime = {name: sum(len(process.distribution(unit, sample)) for unit, sample in likelihood_units.items())
                       for name, process in regimes.items()}
    for history, support in dated["histories"].items():
        dates_at = fossil_origin.source_chronology(counted_units, regimes, events, sections[history], support["fit_support"])
        differences = {}
        for name, contrast in contrasts.items():
            left, right = (dates._age(events[contrast[side]], sections[history]) for side in ("left", "right"))
            differences[name] = (left[0]-right[0], left[1]-right[1])
        for cell in support["fit_support"]:
            for y, area, polygon in _strata(cell, dates_at, climates, differences):
                event_ages = {name: dates._at_y(affine, y) for name, affine in dates_at.items()}
                slab_fit_mass = Fraction()
                weight = proxy._bounded(chron_prior[history] * area / rectangle)
                dated_mass = proxy._bounded(dated_mass + weight)
                for climate, (edges, occurrence) in climates.items():
                    climate_fit_mass = Fraction()
                    for regime, process in regimes.items():
                        evaluated += work_per_regime[regime]
                        require(evaluated <= proxy.MAX_CELLS, "RESOURCE_LIMIT")
                        fit_mass = proxy._bounded(weight * climate_prior[climate] * process_prior[regime])
                        if visit_process_cell is not None and fit_mass:
                            # A calibrated response can revive a history excluded by the
                            # nominal detector. Supply its prior mass before applying counts.
                            visit_process_cell(climate, regime, process, event_ages, (edges,occurrence), counted_units, fit_mass)
                        if visit_prior_cell is not None and fit_mass:
                            visit_prior_cell(history, climate, regime, process, event_ages, (edges, occurrence),
                                             counted_units, polygon, area, fit_mass)
                        held_mass = Fraction(1)
                        for unit, s in likelihood_units.items():
                            p = process.detection_probability(unit, s, event_ages, (edges, occurrence))
                            pmass = likelihood(s["effort"], *s["count"], p)
                            if s["role"] == "fit":
                                fit_mass = proxy._bounded(fit_mass*pmass)
                            else:
                                held_mass = proxy._bounded(held_mass*pmass)
                        climate_fit_mass = proxy._bounded(climate_fit_mass + fit_mass)
                        fit[climate] = proxy._bounded(fit[climate] + fit_mass)
                        archive_mass[history] = proxy._bounded(archive_mass[history] + fit_mass)
                        process_mass[regime] = proxy._bounded(process_mass[regime] + fit_mass)
                        joint[climate] = proxy._bounded(joint[climate] + fit_mass*held_mass)
                    slab_fit_mass = proxy._bounded(slab_fit_mass + climate_fit_mass)
                    if visit_fitted_cell is not None and climate_fit_mass:
                        visit_fitted_cell(history, climate, polygon, area, climate_fit_mass)
                for name, difference in differences.items():
                    delta = dates._at_y(difference, y)
                    outcome = "left_earlier" if delta > 0 else "right_earlier" if delta < 0 else "same_age"
                    order_mass[name][outcome] = proxy._bounded(order_mass[name][outcome] + slab_fit_mass)
    total = proxy._bounded(sum(fit.values()))
    require(0 <= sum(joint.values()) <= total <= dated_mass <= 1 and
            sum(archive_mass.values()) == total == sum(process_mass.values()), "FOSSIL_POSTERIOR_NORMALIZATION")
    require(all(sum(masses.values()) == total for masses in order_mass.values()), "FOSSIL_POSTERIOR_NORMALIZATION")
    orders = {name: {"left": contrasts[name]["left"], "right": contrasts[name]["right"],
                     **{key:_ratio(mass,total) for key,mass in masses.items()}} for name,masses in order_mass.items()}
    origin_scope = family_scope if holdout_blocked else {}
    if process_record["format"] == fossil_origin.PROCESS:
        origin_scope = {**family_scope, "fossil_origin_law": fossil_origin.ORIGIN_LAW}
    probabilities = {k:_ratio(v,total) for k,v in fit.items()}
    return {"format":RESULT, "request":adopted_digest, "source_digests":sorted(used), "prior":q["prior"],
            "proxy_request":q["proxy_request"], "law":LAW, "fossil_observation_law":proxy.LAW,
            "status":"CONDITIONAL" if total else "OPEN",
            "resolution":"EXACT_POLYGON_INTEGRAL" if total else "ZERO_FIT_EVIDENCE_UNDER_ADOPTED_PRIOR",
            "date_fit_prior_mass":format_q(dated_mass), "fit_evidence":format_q(total),
            **({"chronology_order_posterior": orders} if ordered else {}),
            **origin_scope,
            "fit_evidence_by_climate":{k:format_q(v) for k,v in fit.items()}, "climate_posterior":probabilities,
            "chronology_posterior":{k:_ratio(v,total) for k,v in archive_mass.items()},
            "preservation_posterior":{k:_ratio(v,total) for k,v in process_mass.items()},
            "target_history":q["target_history"], "target_posterior":probabilities[q["target_history"]],
            "heldout_event_probability":_ratio(sum(joint.values()), total) if heldout else None,
            "heldout_event_probability_by_climate":{k:_ratio(joint[k],v) if heldout else None for k,v in fit.items()},
            **({"heldout_prediction_blocker": "SHARED_FIT_OR_TUNED_FAMILY"} if holdout_blocked else {}),
            "excluded_units":sorted(k for k,v in samples.items() if v["role"]=="tuned" or v["count"] is None),
            "numerical_integration_error":"0/1", "physical_independence_established":False,
            "empirical_confirmation_established":False, "native_kernel_checked":False}
