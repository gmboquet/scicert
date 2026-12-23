"""Conditional trap-charge bounds using fossil likelihood and thermal history on one dated section system."""
from collections.abc import Mapping
from fractions import Fraction

from scicert.core.codec import decode, raw_digest
from scicert.core.errors import require
from scicert.numerics.rational import format_q
from . import basin_thermal_history as thermal
from . import chronology_proxy as proxy
from . import fossil_history_posterior as fossils
from . import joint_chronology as dates
from . import reservoir_charge as charge

REQUEST = "scicert-fossil-conditioned-charge/1"
RESULT = "scicert-fossil-conditioned-charge-result/1"


def _partition_check(proxy_request, dated_request, thermal_request, events, regimes, original):
    """Reject family or raw-source reuse between protected and fitted/tuned evidence."""
    trained, heldout = set(), set()

    def account(role, *ids):
        (heldout if role in ("heldout", "withheld") else trained).update(ids)

    for row in dated_request["controls"]:
        control = original(row["source"])
        account(row["role"], row["source"], control["location"]["family"])
    for row in proxy_request["observations"]:
        require(type(row.get("role")) is str and type(row.get("family")) is str, "FOSSIL_CHARGE_FOSSIL_REGISTER")
        sample = original(row["acquisition"])
        horizons = {sample["event"]}
        for regime in regimes.values():
            horizons.update(event for event,_ in regime.distribution(sample["unit"],sample))
        account(row["role"], row["acquisition"], row["family"], *(events[key]["family"] for key in horizons))
    for row in thermal_request["observations"]:
        measured = original(row["source"])
        account(row["partition"], row["source"], row["family"], events[measured["after_event"]]["family"])
    require(trained.isdisjoint(heldout), "FOSSIL_CHARGE_PARTITION_OVERLAP")


def evaluate(request, *, adopted_digest, attachments):
    return _evaluate(request, adopted_digest=adopted_digest, attachments=attachments)


def _evaluate(request, *, adopted_digest, attachments, visit_compatible=None):
    require(type(request) is bytes and raw_digest(request) == adopted_digest and isinstance(attachments, Mapping),
            "FOSSIL_CHARGE_REQUEST")
    q = decode(request, dates.LIMITS)
    thermal._fields(q, ("format","fossil_request","charge_request","formation","trap","checkpoint","threshold_kg",
                        "climate_to_thermal","refinement_depth"))
    require(q["format"] == REQUEST and type(q["refinement_depth"]) is int and 0 <= q["refinement_depth"] <= 12,
            "FOSSIL_CHARGE_REQUEST")
    threshold = dates._number(q["threshold_kg"])
    require(threshold >= 0, "FOSSIL_CHARGE_THRESHOLD")
    used = set()

    def raw(key):
        proxy._digest_ref(key)
        value = attachments.get(key)
        require(type(value) is bytes and len(value) <= dates.LIMITS.bytes and raw_digest(value) == key, "FOSSIL_CHARGE_ORIGINAL")
        used.add(key)
        return value

    def doc(key):
        return decode(raw(key), dates.LIMITS)

    def keys_for(rows, field):
        require(type(rows) is list and all(type(row) is dict and field in row for row in rows), "FOSSIL_CHARGE_INVENTORY")
        return [row[field] for row in rows]

    charge_raw = raw(q["charge_request"])
    physical = charge.evaluate(charge_raw, adopted_digest=q["charge_request"], attachments=attachments)
    used.update(physical["originals"])
    require(physical["quantity"] == "retained" and all(q[k] == physical[k] for k in ("trap","checkpoint","formation")),
            "FOSSIL_CHARGE_PHYSICAL_TARGET")
    thermal_request = doc(physical["thermal_request"])
    thermal_model = doc(thermal_request["model"])
    chronology = doc(thermal_request["chronology"])
    fossil_raw = raw(q["fossil_request"])
    fossil_request = decode(fossil_raw, dates.LIMITS)
    require(type(fossil_request) is dict, "FOSSIL_CHARGE_FOSSIL_REQUEST")
    study = doc(fossil_request.get("proxy_request"))
    require(type(study) is dict and study.get("chronology") == thermal_request["chronology"]
            and study.get("chronology_support") == "fit", "FOSSIL_CHARGE_SHARED_CHRONOLOGY")
    fossil_keys = [fossil_request.get("prior"), fossil_request["proxy_request"], study["chronology"],
                   chronology["model"], chronology["calibration"], study.get("process"), study.get("responses"),
                   *keys_for(chronology["controls"], "source"), *keys_for(study.get("observations"), "acquisition")]
    fossil_files = {key:raw(key) for key in fossil_keys}
    climates = proxy._parse_model(doc(study["responses"]))
    pairing = q["climate_to_thermal"]
    checkpoints = thermal_request["checkpoints_oldest_first"]
    _, histories = thermal._scenarios(thermal_model, checkpoints)
    require(type(pairing) is dict and set(pairing) == set(climates)
            and all(type(name) is str and name in histories for name in pairing.values()), "FOSSIL_CHARGE_PAIRING")
    source_mass, initial, stages = charge._charge_parameters(doc(physical["charge_law"]), thermal_model, checkpoints,
                                                             q["formation"], q["trap"])
    _, sections = dates._model(doc(chronology["model"]))
    events = {row["id"]: dates._location(row) for row in chronology["events"]}
    readings = thermal._measurements(thermal_request["observations"], doc, q["formation"], thermal_model["observable"], checkpoints[1:])
    fitted = thermal._measured_rows(readings, "fit")
    age_models = {archive: {key: dates._age(events[key], stratigraphy) for key in checkpoints}
                  for archive,stratigraphy in sections.items()}

    samples, _ = proxy._observations(study["observations"], doc, events)
    regimes = proxy._parse_process(doc(study["process"]), samples, events)
    _partition_check(study, chronology, thermal_request, events, regimes, doc)
    bounds = {name:[Fraction(), Fraction()] for name in ("conditioning", "event", "complement")}
    visits = 0

    def integrate(archive, climate, polygon, area, mass):
        nonlocal visits
        scenario = histories[pairing[climate]]
        ages = age_models[archive]
        pending = [(polygon, area, q["refinement_depth"])]
        while pending:
            points, piece_area, depth = pending.pop()
            visits += len(checkpoints) + len(fitted)
            require(visits <= 262144, "RESOURCE_LIMIT")
            y = [point[1] for point in points]
            domain = (min(y), max(y))
            path = charge._trajectory(domain, ages, checkpoints, scenario["rates"], source_mass, initial, stages)
            fits_all = True
            fits_any = True
            intercept, slope, error = scenario["operator"]
            for record in fitted.values():
                lower, upper = path[record["after_event"]]["converted_fraction"]
                observed_low, observed_high = record["band"]
                nominal_lo, nominal_hi = intercept+slope*lower, intercept+slope*upper
                fits_any &= nominal_lo <= observed_high+error and nominal_hi >= observed_low-error
                fits_all &= observed_low-error <= nominal_lo and nominal_hi <= observed_high+error
            if not fits_any:
                continue
            low, high = path[q["checkpoint"]]["retained"]
            if depth and (not fits_all or low < threshold <= high):
                middle = sum(domain)/2
                for plane in ((0, 1, -middle), (0, -1, middle)):
                    half = dates._clip(points,plane)
                    size = fossils._area(half)
                    if size:
                        pending.append((half,size,depth-1))
                continue
            if visit_compatible is not None:
                visit_compatible(archive, climate, points, fits_all, ages, scenario["rates"])
            weight = proxy._bounded(mass * piece_area / area)
            for name, definite, possible in (("conditioning", fits_all, True), ("event", fits_all and low >= threshold, high >= threshold),
                                            ("complement", fits_all and high < threshold, low < threshold)):
                if definite:
                    bounds[name][0] = proxy._bounded(bounds[name][0] + weight)
                if possible:
                    bounds[name][1] = proxy._bounded(bounds[name][1] + weight)

    fossil_result = fossils._integrate(fossil_raw, q["fossil_request"], fossil_files, visit_fitted_cell=integrate)
    total = Fraction(fossil_result["fit_evidence"])
    require(all(0 <= lower <= upper <= total for lower, upper in bounds.values()), "FOSSIL_CHARGE_NORMALIZATION")
    conditional = None
    if bounds["conditioning"][0]:
        low,high = bounds["event"]
        comp_low,comp_high = bounds["complement"]
        conditional = dates._wire((low/(low+comp_high) if low else Fraction(0),
                                    high/(high+comp_low) if high else Fraction(0)))
    return {"format": RESULT, "request":adopted_digest,"originals":sorted(used), "formation":q["formation"],"trap":q["trap"],
            "checkpoint":q["checkpoint"],"threshold_kg":q["threshold_kg"],"event":"retained-mass-at-least-threshold",
            "status":"CONDITIONAL" if conditional is not None else "OPEN",
            "resolution":("CONDITIONAL_PROBABILITY_ENCLOSED" if conditional is not None else
                          "ZERO_CONDITIONING_EVIDENCE" if bounds["conditioning"][1]==0 else "POSITIVE_CONDITIONING_MASS_UNRESOLVED"),
            "dated_fossil_fit_evidence":format_q(total),"conditioning_mass":dates._wire(bounds["conditioning"]),
            "joint_event_mass":dates._wire(bounds["event"]),"conditional_probability":conditional,
            "shared_chronology":study["chronology"],"climate_to_thermal":pairing,"fit_maturity_samples":sorted(fitted),
            "maturity_condition":"all fitted nominal indices within their observed bands expanded by the adopted residual bound",
            "probability_law":"posterior over chronology, climate and preservation with deterministic climate-to-thermal pairing",
            "charge_parameter_uncertainty":"bounds valid throughout the supplied physical parameter intervals",
            "maturity_rows_excluded_from_fit":sorted(set(readings)-set(fitted)),
            "heldout_or_tuned_observations_used_to_fit":False,"reservoir_presence_established":False,
            "physical_law_calibration_established": False,"native_kernel_checked": False}
