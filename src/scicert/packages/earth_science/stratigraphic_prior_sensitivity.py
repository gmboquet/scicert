"""Bound physical target probabilities under an adopted convex family of history priors."""
from scicert.core.errors import require
from scicert.evidence import continuous_history as history
from scicert.evidence import finite_world_measurements as models
from scicert.evidence import joint_chronology as chronology

from . import stratigraphic_mode_weights as modes

FIELD = "prior_sensitivity"
HULL = "target_event_probability_over_prior_family"
LAW = "convex-contamination-around-registered-prior/v1"
BINDING = "STRATIGRAPHIC_PRIOR_SENSITIVITY"
RETAIN_MODES = "retain_modes"
MODE_VERTICES = "history_mode_probabilities_by_prior_family_vertex"
ARCHIVES = "archive_probabilities_over_prior_family"
WORLDS = "archive_and_world_probabilities_over_prior_family"
MODE_KIND = "history_mode_prior_family_result_kind"


def read_query(request):
    if FIELD not in request:
        return None
    q = request[FIELD]
    required = {"baseline", "contamination", "alternatives"}
    require(type(q) is dict and required <= q.keys() <= required | {RETAIN_MODES}
            and type(q.get(RETAIN_MODES, False)) is bool, BINDING)
    baseline, alternatives = q["baseline"], q["alternatives"]
    require(models._name(baseline) and type(alternatives) is list and 1 <= len(alternatives) <= 63
            and all(models._name(name) for name in alternatives), BINDING)
    require(baseline not in alternatives and len(set(alternatives)) == len(alternatives), BINDING)
    registered = request.get("history_priors")
    require(type(registered) is dict and {baseline, *alternatives} <= registered.keys(), BINDING)
    contamination = chronology._number(q["contamination"])
    require(0 <= contamination <= 1, BINDING)
    return baseline, contamination, sorted(alternatives)


def _vertices(priors, query, budget):
    baseline, fraction, alternatives = query
    base = priors[baseline]
    yield baseline, base
    if fraction == 0:
        return
    for name in alternatives:
        alt = priors[name]
        yield name, {world: budget.fraction((1 - fraction) * base[world] + fraction * alt[world]) for world in base}


def _vertex(totals, prior, budget, *, events=("event", "complement"), probability_field="target_event_probability"):
    fields = ("evidence", *events)
    mass = dict.fromkeys(fields, history.ZERO)
    for world, weight in prior.items():
        budget.tick()
        values = totals[world]
        for key in fields:
            mass[key] = history._add(mass[key], history._scale(values[key], weight))
    evidence = mass["evidence"]
    target = history._probability(*(mass[key] for key in events)) if evidence[0] > 0 else None
    if target is not None:
        status = "BOUNDED"
    else:
        status = "ZERO_EVIDENCE" if evidence[1] == 0 else "POSITIVE_NORMALIZER_UNRESOLVED"
    return {"status": status, "normalizer": history._wire(evidence), probability_field: history._wire(target)}, target


def evaluate_family(query, registration, totals, priors, budget, *,
                    events=("event", "complement"), probability_field="target_event_probability"):
    reports, bounds = {}, []
    for name, prior in _vertices(priors, query, budget):
        report, probability = _vertex(totals, prior, budget, events=events, probability_field=probability_field)
        reports[name] = report
        bounds.append(probability)
    hull = None
    if all(band is not None for band in bounds):
        hull = history._wire((min(band[0] for band in bounds), max(band[1] for band in bounds)))
    return {"law": LAW, "registration": registration, "vertices": reports}, hull


def publish(phase, query, registration, totals, priors, budget):
    phase[FIELD], phase[HULL] = evaluate_family(query, registration, totals, priors, budget)
    if registration.get(RETAIN_MODES, False):
        vertices = dict(_vertices(priors, query, budget))
        reports, archives, worlds = modes.summarize(
            totals, vertices, budget, mass_field="evidence", normalizer_field="normalizer")
        phase.update({MODE_VERTICES: reports, ARCHIVES: archives, WORLDS: worlds, MODE_KIND: modes.result_kind(reports)})
