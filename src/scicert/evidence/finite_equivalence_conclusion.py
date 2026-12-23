"""Review a preregistered exact equivalence test for a common binary mean."""

from collections.abc import Mapping

from ..core.codec import decode, raw_digest
from ..core.errors import require
from ..numerics.rational import format_q, rational
from .finite_detection_conclusion import (
    OBSERVATIONS, _MAX_COUNT, _fields, _original, _success_probability, _upper_tail,
)


REQUEST = "scicert-finite-binary-equivalence-request/1"
RESULT = "scicert-finite-binary-equivalence-result/1"


def review_finite_equivalence_conclusion(request_raw, *, adopted_digest, originals):
    """Check two one-sided null risks and power on the selected reference law."""
    require(type(request_raw) is bytes and raw_digest(request_raw) == adopted_digest
            and isinstance(originals, Mapping), "FINITE_EQUIVALENCE_ADOPTION")
    request = decode(request_raw)
    _fields(request, {
        "format", "design", "count", "minimum_detections", "maximum_detections", "lower_margin",
        "upper_margin", "alpha", "minimum_power", "reference_law", "observations",
    }, "FINITE_EQUIVALENCE_REQUEST")
    count, low_count, high_count = (request[key] for key in ("count", "minimum_detections", "maximum_detections"))
    require(request["format"] == REQUEST and request["design"] == "fixed-iid-exact-binary/1"
            and all(type(item) is int for item in (count, low_count, high_count))
            and 1 <= low_count <= high_count < count <= _MAX_COUNT, "FINITE_EQUIVALENCE_DESIGN")
    lower, upper, alpha, minimum_power = (
        rational(request[key], 64) for key in ("lower_margin", "upper_margin", "alpha", "minimum_power")
    )
    require(0 < lower < upper < 1 and 0 < alpha < 1 and 0 < minimum_power <= 1,
            "FINITE_EQUIVALENCE_CRITERIA")
    reference = _success_probability(_original(originals, request["reference_law"]))
    require(lower < reference < upper, "FINITE_EQUIVALENCE_REFERENCE")

    # A binomial count increases stochastically with its common mean. The lower
    # boundary controls its upper tail; the upper boundary controls failures.
    lower_risk = _upper_tail(count, low_count, lower)
    upper_risk = _upper_tail(count, count - high_count, 1 - upper)
    require(max(lower_risk, upper_risk) <= alpha, "FINITE_EQUIVALENCE_RISK")
    reference_power = _upper_tail(count, low_count, reference) - _upper_tail(count, high_count + 1, reference)

    observation = _original(originals, request["observations"])
    _fields(observation, {"format", "flags"}, "FINITE_EQUIVALENCE_OBSERVATIONS")
    flags = observation["flags"]
    require(observation["format"] == OBSERVATIONS and type(flags) is list and len(flags) == count
            and all(type(flag) is bool for flag in flags), "FINITE_EQUIVALENCE_OBSERVATIONS")
    detections = sum(flags)
    passed = low_count <= detections <= high_count
    if reference_power < minimum_power:
        reason = "INSUFFICIENT_REFERENCE_POWER"
    elif not passed:
        reason = "OBSERVATION_OUTSIDE_ACCEPTANCE_RANGE"
    else:
        reason = "BOTH_ONE_SIDED_NULLS_REJECTED"
    return {
        "format": RESULT, "request_sha256": adopted_digest,
        "originals": {role: request[role] for role in ("reference_law", "observations")},
        "status": "VERIFIED_CONDITIONAL" if reason == "BOTH_ONE_SIDED_NULLS_REJECTED" else "OPEN",
        "reason": reason, "count": count, "detections": detections,
        "margins": {"lower": request["lower_margin"], "upper": request["upper_margin"]},
        "acceptance_range": {"minimum_detections": low_count, "maximum_detections": high_count},
        "boundary_rejection_probabilities": {"lower": format_q(lower_risk), "upper": format_q(upper_risk)},
        "conditional_size_upper_bound": format_q(max(lower_risk, upper_risk)),
        "estimand": "common-bernoulli-mean", "design": request["design"],
        "observed_one_sided_p_values": {
            "lower": format_q(_upper_tail(count, detections, lower)),
            "upper": format_q(_upper_tail(count, count - detections, 1 - upper)),
        },
        "design_acceptance_range_met": passed,
        "both_one_sided_nulls_rejected_under_adopted_design": passed,
        "reference_mean": format_q(reference), "reference_power": format_q(reference_power),
        "minimum_power": request["minimum_power"], "alpha": request["alpha"], "arithmetic": "exact-rational",
        "study_sampling_established": False, "measurement_correspondence_established": False,
        "empirical_equivalence_established": False, "scientific_qualification_established": False,
    }
