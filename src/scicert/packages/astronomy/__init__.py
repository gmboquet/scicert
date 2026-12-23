"""Host-verified distance ranges from bounded, zero-point-corrected stellar parallax."""
from collections.abc import Mapping
from fractions import Fraction
import re

from scicert.core.budget import Limits
from scicert.core.codec import decode, raw_digest
from scicert.core.errors import VerificationError, require
from scicert.packages.evidence import original_document
from scicert.numerics.rational import format_q, interval, rational

from scicert.packages.answer_outputs import Category, Enclosure

NAME = "astronomy"
VERSION = "1.0"

ANSWER_OUTPUTS = {"parallax_distance": {
    "decision": Category("decision"), "distance": Enclosure("distance_range", unit_field="distance_unit"),
}}
CONSTRUCTORS = {
    "parallax_distance": (
        "observation_digest", "calibration_digest", "target", "distance_unit",
        "lower_distance", "upper_distance",
    )
}
INFERENCE = {"parallax_distance"}
VALIDATION = set()

REQUEST = "scicert-astronomy-parallax-distance-request/1"
OBSERVATION = "scicert-astronomy-parallax-observation/1"
CALIBRATION = "scicert-astronomy-parallax-zero-point/1"
ARCSECONDS = {"arcsec": Fraction(1), "mas": Fraction(1, 1000), "uas": Fraction(1, 1_000_000)}
PARSECS = {"pc": 1, "kpc": 1000}


def _label(item):
    return type(item) is str and bool(item) and item == item.strip()


def check_arguments(profile, value):
    require(type(profile) is str and profile in CONSTRUCTORS and isinstance(value, Mapping),
            "ASTRONOMY_ARGUMENTS")
    fields = set(CONSTRUCTORS[profile])
    require(set(value) == fields or (set(value) == fields | {"format"} and
            value["format"] == "scicert-language-parallax-distance/1"), "ASTRONOMY_ARGUMENTS")
    for key in ("observation_digest", "calibration_digest"):
        require(type(value[key]) is str and re.fullmatch(r"sha256:[0-9a-f]{64}", value[key]),
                "ASTRONOMY_DIGEST")
    require(_label(value["target"]), "ASTRONOMY_TARGET")
    require(type(value["distance_unit"]) is str and value["distance_unit"] in PARSECS,
            "ASTRONOMY_DISTANCE_UNIT")
    low, high = (rational(value[k]) for k in ("lower_distance", "upper_distance"))
    require(0 < low <= high, "ASTRONOMY_DISTANCE_INTERVAL")


def _wire(q):
    try:
        text = format_q(q)
    except ValueError as error:
        raise VerificationError("RATIONAL_LIMIT", "Distance interval exceeds decimal encoding capacity") from error
    require(len(text) <= Limits().string_chars, "STRING_LIMIT")
    return text


def _angular_scale(unit):
    require(type(unit) is str and unit in ARCSECONDS, "ASTRONOMY_ANGLE_UNIT")
    return ARCSECONDS[unit]


def verify(profile, value, store, request_bytes):
    """Invert a strictly positive true parallax after removing bounded additive errors.

    Each registered interval is a hard enclosure in its own angular unit. The
    coverage is conditional on the original bounds and their joint applicability.
    """
    check_arguments(profile, value)
    require(type(request_bytes) is bytes, "SCIENTIFIC_INDEPENDENT_REQUEST_REQUIRED")
    target = {key: value[key] for key in CONSTRUCTORS[profile]}
    require(decode(request_bytes) == {"format": REQUEST, **target}, "ASTRONOMY_REQUEST_TARGET")
    observation = original_document(
        store, value["observation_digest"], format_id=OBSERVATION,
        fields=("target", "solution", "reported", "unit", "error_bounds", "error_semantics"),
        original_error="ASTRONOMY_ORIGINAL_REQUIRED", schema_error="ASTRONOMY_ORIGINAL_FIELDS",
    )
    calibration = original_document(
        store, value["calibration_digest"], format_id=CALIBRATION,
        fields=("solution", "unit", "zero_point_bounds", "convention"),
        original_error="ASTRONOMY_ORIGINAL_REQUIRED", schema_error="ASTRONOMY_ORIGINAL_FIELDS",
    )
    require(observation["target"] == value["target"] and _label(observation["solution"])
            and calibration["solution"] == observation["solution"], "ASTRONOMY_SOLUTION_TARGET")
    require(observation["error_semantics"] == "hard-additive-error-bounds"
            and calibration["convention"] == "reported=true+zero_point+error", "ASTRONOMY_ERROR_MODEL")
    obs_scale = _angular_scale(observation["unit"])
    cal_scale = _angular_scale(calibration["unit"])
    reading = rational(observation["reported"]) * obs_scale
    err_low, err_high = interval(observation["error_bounds"])
    zero_low, zero_high = interval(calibration["zero_point_bounds"])
    low = reading - zero_high * cal_scale - err_high * obs_scale
    high = reading - zero_low * cal_scale - err_low * obs_scale
    requested_low, requested_high = (rational(value[k]) for k in ("lower_distance", "upper_distance"))
    distance = None
    if high <= 0:
        decision = "NO_POSITIVE_PARALLAX_IN_BOUNDS"
    else:
        scale = PARSECS[value["distance_unit"]]
        nearest = Fraction(1, scale) / high
        farthest = Fraction(1, scale) / low if low > 0 else None
        distance = {"lower": _wire(nearest), "upper": _wire(farthest) if farthest is not None else None,
                    "upper_unbounded": farthest is None}
        if farthest is not None and requested_low <= nearest and farthest <= requested_high:
            decision = "WITHIN_REQUESTED_INTERVAL"
        elif requested_high < nearest or (farthest is not None and requested_low > farthest):
            decision = "DISJOINT_FROM_REQUESTED_INTERVAL"
        else:
            decision = "PARTIAL_OVERLAP"
    result = {
        "format": "scicert-astronomy-parallax-distance-result/1", "decision": decision,
        "target": value["target"], "astrometric_solution": observation["solution"],
        "observation_digest": value["observation_digest"], "calibration_digest": value["calibration_digest"],
        "corrected_parallax_arcsec": {"lower": _wire(low), "upper": _wire(high)},
        "distance_unit": value["distance_unit"], "distance_range": distance,
        "requested_distance_range": {"lower": value["lower_distance"], "upper": value["upper_distance"]},
        "model": "distance_pc = 1 / true_parallax_arcsec for true_parallax_arcsec > 0",
        "uncertainty_scope": "outer bounds conditional on the supplied error and zero-point enclosures",
        "posterior_or_confidence_level_established": False,
        "empirical_qualification_established": False, "kernel_checked": False,
    }
    return {"status": "OPEN", "request_sha256": raw_digest(request_bytes), profile: result}
