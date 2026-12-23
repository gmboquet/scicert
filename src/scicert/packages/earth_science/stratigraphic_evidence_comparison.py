"""Compare predictive likelihoods of two adopted original history alternatives."""
from scicert.core.errors import require
from scicert.evidence import continuous_history as history
from scicert.evidence import finite_world_measurements as models, joint_chronology as dates

FIELD = "history_evidence_comparison"
BINDING = "STRATIGRAPHIC_HISTORY_EVIDENCE_COMPARISON"
DATE_LAW = "heldout-date-probability-given-fitted-history/v1"
READING_LAW = "signed-reading-density-given-fitted-history/v1"


def read(request):
    if FIELD not in request:
        return None
    registration = request[FIELD]
    require(type(registration) is dict and registration.keys() == {"alternatives", "minimum_factor"}, BINDING)
    pair = registration["alternatives"]
    require(type(pair) is list and len(pair) == 2, BINDING)
    identities = []
    for candidate in pair:
        require(type(candidate) is dict and candidate.keys() == {"archive", "world"}, BINDING)
        archive = dates._id(candidate["archive"])
        require(models._name(candidate["world"]), BINDING)
        identities.append((archive, candidate["world"]))
    factor = dates._number(registration["minimum_factor"])
    require(identities[0] != identities[1] and factor >= 1, BINDING)
    return (*identities, factor)


def _ratio(numerator, denominator, budget, *, unit=False):
    if denominator[0] <= 0:
        return None
    lower = budget.fraction(numerator[0] / denominator[1])
    upper = budget.fraction(numerator[1] / denominator[0])
    return lower, min(1, upper) if unit else upper


def _decision(fit, likelihood, threshold, budget):
    if any(b[1] == 0 for b in fit):
        return "baseline-zero-evidence"
    first, second = likelihood
    if first is None or second is None:
        return "baseline-normalizer-unresolved"
    if first[1] == second[1] == 0:
        return "both-outcomes-zero"
    first_lo, first_hi = (budget.fraction(threshold * end) for end in first)
    second_lo, second_hi = (budget.fraction(threshold * end) for end in second)
    if first[0] > second_hi:
        return "first-favored"
    if second[0] > first_hi:
        return "second-favored"
    if first[1] <= second_lo and second[1] <= first_lo:
        return "within-factor"
    return "unresolved"


def publish(registration, pair, fitted, updated, budget, *, dates_only):
    first, second, threshold = pair
    fitted_bands = [fitted[id]["evidence"] for id in (first, second)]
    updated_bands = [updated[id]["evidence"] for id in (first, second)]
    likelihoods = [_ratio(new, old, budget, unit=dates_only)
                   for old, new in zip(fitted_bands, updated_bands, strict=True)]
    first_likelihood, second_likelihood = likelihoods
    factor = None
    if first_likelihood is not None and second_likelihood is not None:
        factor = _ratio(first_likelihood, second_likelihood, budget)
    return {"registration": registration, "law": DATE_LAW if dates_only else READING_LAW,
            "alternatives": [{"fitted_evidence": history._wire(old), "updated_evidence": history._wire(new),
                              "predictive_likelihood": history._wire(likelihood)}
                             for old, new, likelihood in zip(fitted_bands, updated_bands, likelihoods, strict=True)],
            "first_to_second_factor": history._wire(factor),
            "status": _decision(fitted_bands, likelihoods, threshold, budget)}
