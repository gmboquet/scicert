"""Separate exact finite-law support from a model-conditional detection decision."""

from collections.abc import Mapping
from fractions import Fraction

from ..core.codec import decode, raw_digest
from ..core.errors import require
from ..language.v1.stochastic import FiniteLaw
from ..numerics.binomial import binomial_tail_numerator
from ..numerics.rational import format_q, rational


REQUEST = "scicert-finite-binary-conclusion-request/1"
OBSERVATIONS = "scicert-finite-binary-observations/1"
RESULT = "scicert-finite-binary-conclusion-result/1"
_MAX_COUNT = 128


def _fields(document, expected, code):
    require(type(document) is dict and set(document) == expected, code)


def _original(originals, pin):
    require(type(pin) is str, "FINITE_DETECTION_ORIGINAL")
    raw = originals.get(pin)
    require(type(raw) is bytes and raw_digest(raw) == pin, "FINITE_DETECTION_ORIGINAL")
    return decode(raw)


def _success_probability(document):
    law = FiniteLaw.from_document(document)
    require(all(type(value) is bool for value in law.support), "FINITE_DETECTION_BINARY_LAW")
    probability = law.probability(True)
    require(probability.denominator.bit_length() <= 64, "FINITE_DETECTION_LAW_LIMIT")
    return probability


def _upper_tail(count, threshold, probability):
    numerator, denominator = probability.numerator, probability.denominator
    return Fraction(
        binomial_tail_numerator(count, threshold, numerator, denominator), denominator**count,
    )


def review_finite_detection_conclusion(request_raw: bytes, *, adopted_digest: str,
                                       originals: Mapping[str, bytes]) -> dict:
    """Review two bounded conclusions under the adopted exact iid binary design.

    Support exclusion is model-relative. Failure to reject never supplies an
    absence claim in this profile, even if the selected alternative has high
    power. The inputs and separate physical measurement premises are adopted.
    """
    require(type(request_raw) is bytes and raw_digest(request_raw) == adopted_digest
            and isinstance(originals, Mapping), "FINITE_DETECTION_ADOPTION")
    request = decode(request_raw)
    _fields(request, {"format", "design", "claim", "null_law", "alternative_law", "observations",
                      "count", "threshold", "alpha", "minimum_effect", "minimum_power"},
            "FINITE_DETECTION_REQUEST")
    require(request["format"] == REQUEST and request["design"] == "fixed-iid-exact-binary/1",
            "FINITE_DETECTION_DESIGN")
    require(request["claim"] in ("logical_falsification", "absence"), "FINITE_DETECTION_CLAIM")
    count, threshold = request["count"], request["threshold"]
    require(type(count) is int and type(threshold) is int and 1 <= threshold <= count <= _MAX_COUNT,
            "FINITE_DETECTION_DESIGN")
    alpha, effect, minimum_power = (
        rational(request[key], 64) for key in ("alpha", "minimum_effect", "minimum_power")
    )
    require(0 < alpha < 1 and 0 < effect <= 1 and 0 < minimum_power <= 1, "FINITE_DETECTION_CRITERIA")
    null = _success_probability(_original(originals, request["null_law"]))
    alternative = _success_probability(_original(originals, request["alternative_law"]))
    require(alternative - null >= effect, "FINITE_DETECTION_ALTERNATIVE")
    observed = _original(originals, request["observations"])
    _fields(observed, {"format", "flags"}, "FINITE_DETECTION_OBSERVATIONS")
    flags = observed["flags"]
    require(observed["format"] == OBSERVATIONS and type(flags) is list and len(flags) == count
            and all(type(flag) is bool for flag in flags), "FINITE_DETECTION_OBSERVATIONS")

    hits = sum(flags)
    null_risk = _upper_tail(count, threshold, null)
    require(null_risk <= alpha, "FINITE_DETECTION_RISK")
    power = _upper_tail(count, threshold, alternative)
    pattern = null**hits * (1 - null)**(count - hits)
    if request["claim"] == "logical_falsification":
        status, reason = (("REJECTED", "OBSERVATION_IN_NULL_SUPPORT") if pattern > 0
                          else ("VERIFIED_CONDITIONAL", "OBSERVATION_OUTSIDE_EXACT_NULL_SUPPORT"))
    else:
        status = "OPEN"
        reason = ("INSUFFICIENT_POWER_FOR_SELECTED_EFFECT" if power < minimum_power
                  else "ABSENCE_REQUIRES_OWN_BOUND")
    return {
        "format": RESULT, "request_sha256": adopted_digest,
        "originals": {role: request[role] for role in ("null_law", "alternative_law", "observations")},
        "claim": request["claim"], "status": status, "reason": reason,
        "count": count, "detections": hits, "threshold": threshold,
        "null_pattern_probability": format_q(pattern), "null_rejection_probability": format_q(null_risk),
        "statistical_rejection_under_adopted_design": hits >= threshold,
        "alternative_effect": format_q(alternative - null), "detection_power": format_q(power),
        "logical_refutation_under_adopted_law": pattern == 0,
        "empirical_absence_established": False, "scientific_qualification_established": False,
    }
