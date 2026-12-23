"""Forecast a joint rectangle of withheld proxy readings at one physical state."""
from scicert.core.errors import require
from scicert.evidence import calibrated_proxy_posterior as predictive
from scicert.evidence import continuous_history as history
from . import stratigraphic_prior_sensitivity as sensitivity

FIELD = "joint_future_readings"
NAMED = "joint_future_reading_probabilities_by_prior"
HULL = "joint_future_reading_probability_over_priors"
KIND = "joint_future_reading_result_kind"
INCLUDE_FAMILY = "include_prior_family"
FAMILY = "joint_future_reading_prior_sensitivity"
FAMILY_HULL = "joint_future_reading_probability_over_prior_family"
FAMILY_KIND = "joint_future_reading_prior_family_result_kind"
VERTEX_PROBABILITY = "joint_future_reading_probability"
ERROR = "STRATIGRAPHIC_JOINT_FUTURE_READINGS"


def read(request):
    if FIELD not in request:
        return None
    query = request[FIELD]
    require(type(query) is dict and {"channels", "noise_law"} <= query.keys()
            and query.keys() <= {"channels", "noise_law", INCLUDE_FAMILY}
            and query["noise_law"] == predictive.FUTURE_NOISE_LAW
            and type(query.get(INCLUDE_FAMILY, False)) is bool, ERROR)
    if query.get(INCLUDE_FAMILY, False):
        require(sensitivity.read_query(request) is not None, ERROR + "_PRIOR_FAMILY")
    rows, withheld = query["channels"], request["withheld_channels"]
    require(type(rows) is dict and 2 <= len(rows) <= 64 and type(withheld) is list
            and all(name in withheld and type(row) is dict and row.keys() == {"unit", "lower", "upper"}
                    for name, row in rows.items()), ERROR)
    return query


def register(query, request, ref, curves, likelihood, budget):
    registrations, intervals = {}, []
    for name, interval in sorted(query["channels"].items()):
        archive = {}
        spec = {"channel": name, "noise_law": query["noise_law"], **interval}
        selected = predictive.register_future_reading(
            archive, {"future_reading": spec, "withheld_channels": request["withheld_channels"]},
            ref, curves, likelihood, budget)
        registrations[name] = archive["future_reading"]
        intervals.append(selected)
    return registrations, tuple(intervals)


def masses(row):
    return {"joint_future_reading_event_mass": history._wire(row["joint_future_event"]),
            "joint_future_reading_complement_mass": history._wire(row["joint_future_complement"])}


def publish(output, query, totals, priors, posteriors):
    bands = {}
    for name, prior in priors.items():
        bound = None
        if posteriors[name]["status"] == "BOUNDED":
            event = complement = history.ZERO
            for key, weight in prior.items():
                event = history._add(event, history._scale(totals[key]["joint_future_event"], weight))
                complement = history._add(complement, history._scale(totals[key]["joint_future_complement"], weight))
            bound = history._probability(event, complement)
        bands[name] = bound
    defined = tuple(bands.values())
    output[FIELD] = query
    output[NAMED] = {name: history._wire(band) for name, band in bands.items()}
    output[HULL] = None
    output[KIND] = "unresolved"
    if defined and all(band is not None for band in defined):
        output[HULL] = history._wire((min(lo for lo, _ in defined), max(hi for _, hi in defined)))
        output[KIND] = "exact-posterior-quantities" if all(lo == hi for lo, hi in defined) else "outer-enclosure"


def publish_family(output, registration, family, totals, priors, budget):
    report, hull = sensitivity.evaluate_family(
        family, registration, totals, priors, budget,
        events=("joint_future_event", "joint_future_complement"), probability_field=VERTEX_PROBABILITY)
    output[FAMILY], output[FAMILY_HULL] = report, hull
    output[FAMILY_KIND] = "unresolved"
    if hull is not None:
        exact = all(row[VERTEX_PROBABILITY][0] == row[VERTEX_PROBABILITY][1] for row in report["vertices"].values())
        output[FAMILY_KIND] = "exact-posterior-quantities" if exact else "outer-enclosure"
