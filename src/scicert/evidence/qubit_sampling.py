"""Conditional-on-model sampling bounds for the authenticated qubit cohort."""
from ..core.errors import require
from ..numerics.binomial import lower_binomial_probability
from ..numerics.rational import format_q, rational

LAW = "iid-complete-attempts/v1"
METHOD = "clopper-pearson-completion-envelope/v1"
DYADIC_BITS = 20


def plan_risk(configuration):
    require(type(configuration) is dict and set(configuration) == {"law", "failure_probability"},
            "QUBIT_SAMPLING_PLAN_FIELDS")
    require(configuration["law"] == LAW, "QUBIT_SAMPLING_LAW")
    risk = rational(configuration["failure_probability"], 128)
    require(0 < risk < 1, "QUBIT_SAMPLING_RISK")
    return risk


def _interval(minimum, maximum, successes, failures, risk):
    # A completion has no more than maximum trials and at least the certain
    # outcome counts. Adding trials and lowering the threshold increase the
    # binomial upper tail, so both limits enclose every completed-data interval.
    interval = None
    if minimum:
        tail_risk = risk / 2
        lower = lower_binomial_probability(maximum, successes, tail_risk, DYADIC_BITS)
        upper = 1 - lower_binomial_probability(maximum, failures, tail_risk, DYADIC_BITS)
        interval = {"lower": format_q(lower), "upper": format_q(upper)}
    return {"sample_size": {"minimum": minimum, "maximum": maximum},
            "certain_successes": successes, "certain_failures": failures,
            "failure_probability": format_q(risk), "confidence_interval": interval}


def summarize_sampling(*, scope, outcome, total, accepted, unknown, completed, missing, hits, risk):
    """Allocate risk for selection and the target of the adopted experiment."""
    assumptions = [
        "fixed-attempt-count-and-risk-chosen-before-outcomes",
        "independent-identically-distributed-complete-attempts-for-the-adopted-experiment",
        "recorded-steps-agree-with-the-complete-attempt-variables",
    ]
    if scope == "unconditional":
        selection = {
            "sample_size": {"minimum": total, "maximum": total},
            "certain_successes": total, "certain_failures": 0, "failure_probability": "0/1",
            "confidence_interval": {"lower": "1/1", "upper": "1/1"},
        }
        target = _interval(total, total, hits, total - hits - missing, risk)
    else:
        allocated = risk / 2
        selection = _interval(total, total, accepted, total - accepted - unknown, allocated)
        if scope == "conditional":
            assumptions.append("positive-population-selection-probability")
            target = _interval(accepted, accepted + unknown, hits, completed - hits, allocated)
        else:
            target = _interval(total, total, hits, total - hits - missing, allocated)

    return {
        "method": METHOD,
        "law": LAW,
        "assumptions": assumptions,
        "failure_probability": format_q(risk),
        "simultaneous_coverage_at_least": format_q(1 - risk),
        "coverage_scope": "over-fixed-study-repetitions-for-reported-model-probabilities",
        "dyadic_bits": DYADIC_BITS,
        "selection": selection,
        "target": {**target, "scope": scope, "outcome": outcome,
                   "status": ("MODEL_CONDITIONAL_INTERVAL" if target["confidence_interval"] is not None
                              else "POSSIBLY_EMPTY_SELECTION")},
    }
