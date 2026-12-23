"""Source-bound dated controls and piecewise age-depth observation contracts.

All claims are checked in canonical CE years. Declared axes use an affine
conversion from year/kyr and forward/reverse coordinates. The profile verifies
submitted support and observation compatibility; it does not infer a posterior.

With calibration.offset_model = "common-additive/v1", one unknown age shift
within ±shared_error applies to the whole group. Interpolation errors retain
their separate per-control bounds. Claimed withheld predictions use offsets
consistent with calibration controls alone. Empty calibration support requires
null for every withheld prediction. Overall compatibility requires one offset
consistent with the calibration and withheld controls together.
"""
from __future__ import annotations

from fractions import Fraction
from typing import Any, Mapping

from ..core.budget import Limits
from ..core.store import StoredAttachments
from ..core.codec import canonical as canonical_json, decode, raw_digest
from ..core.errors import VerificationError, require
from ..numerics.rational import rational
from .statistical_procedures import _digest, _fields


CHRONOLOGY_OBSERVATIONS_FORMAT = "scicert-chronology-observations/0.1"
_MAX_CONTROLS = 256
_MAX_SEGMENTS = 128
_MAX_HIATUSES = 64
_MAX_ACQUISITION_BYTES = 1024 * 1024
_ACQUISITION_JSON_LIMITS = Limits(
    bytes=_MAX_ACQUISITION_BYTES, depth=64, nodes=100_000,
)
MEASUREMENT_RECORD = "measurement-record-json/v1"
_ACQUISITION_ATTACHMENT_FORMAT = "scicert-bounded-acquisition-content/0.1"


def _canonical_acquisition_attachment(
    value: Any, attachments: Mapping[str, bytes] | None, code: str, expected_record: dict,
) -> tuple[str, ...]:
    """Return exact-byte and declared strict-canonical-JSON content identities.

    This bounded comparison neither measures similarity nor establishes that two
    distinct acquisitions are physically independent.
    """
    attachment = _fields(value, {
        "format", "sha256", "bytes", "representation",
    }, code)
    require(attachment["format"] == _ACQUISITION_ATTACHMENT_FORMAT and
            attachment["representation"] in ("raw-bytes/v1", "canonical-json/v1", MEASUREMENT_RECORD), code)
    identity = _digest(attachment["sha256"], code)
    declared_bytes = attachment["bytes"]
    require(type(declared_bytes) is int and 0 <= declared_bytes <= _MAX_ACQUISITION_BYTES,
            "RESOURCE_LIMIT" if type(declared_bytes) is int and
            declared_bytes > _MAX_ACQUISITION_BYTES else code)
    if isinstance(attachments, StoredAttachments):
        raw = attachments.get_bounded(identity, _MAX_ACQUISITION_BYTES)
    else:
        require(isinstance(attachments, Mapping), code)
        raw = attachments.get(identity)
    require(type(raw) is bytes, code)
    require(len(raw) <= _MAX_ACQUISITION_BYTES, "RESOURCE_LIMIT")
    require(len(raw) == declared_bytes and raw_digest(raw) == identity, code)
    if attachment["representation"] == "raw-bytes/v1":
        return (identity,)
    try:
        content = canonical_json(
            decode(raw, _ACQUISITION_JSON_LIMITS), _ACQUISITION_JSON_LIMITS,
        )
    except VerificationError as error:
        if error.status == "RESOURCE_LIMIT":
            raise
        raise VerificationError(
            code, "malformed or ambiguous canonical JSON acquisition attachment",
        ) from error
    if attachment["representation"] == MEASUREMENT_RECORD:
        require(content == canonical_json(expected_record, _ACQUISITION_JSON_LIMITS),
                "ACQUISITION_MEASUREMENT_MISMATCH",
                "The original measurement record differs from the values used by the observation model")
    canonical_identity = raw_digest(content)
    return (identity,) if canonical_identity == identity else (identity, canonical_identity)


def _text(value: Any, code: str) -> str:
    require(type(value) is str and bool(value), code)
    return value


def _nonnegative(value: Any, code: str) -> Fraction:
    result = rational(value)
    require(result >= 0, code)
    return result


def _raw_interval(value: Any, code: str) -> tuple[Fraction, Fraction]:
    value = _fields(value, {"lower", "upper"}, code)
    lower, upper = rational(value["lower"]), rational(value["upper"])
    require(lower <= upper, code)
    return lower, upper


def _interval_map(value: Any, keys: set[str], code: str) -> dict[str, Any]:
    require(type(value) is dict and set(value) == keys, code)
    return value


def _overlap(first: dict[str, Fraction], second: dict[str, Fraction]) -> bool:
    return first["lower"] <= second["upper"] and second["lower"] <= first["upper"]


def _apply_common_offset(controls, model_intervals, shared_error):
    """Predict withheld intervals from calibration and compute joint support.

    At a fixed offset d, a control can occur in [L + d, U + d], where [L, U]
    contains its local interpolation uncertainty. An observed interval [a, b]
    therefore permits exactly d in [a - U, b - L].
    """
    prior = {"lower": -shared_error, "upper": shared_error}
    calibration_offsets = []
    withheld_offsets = []
    for control in controls:
        model = model_intervals[control["control_id"]]
        observed = control["observed_interval_canonical"]
        offset = {"lower": observed["lower"] - model["upper"],
                  "upper": observed["upper"] - model["lower"]}
        subset = calibration_offsets if control["partition"] == "calibration" else withheld_offsets
        subset.append(offset)

    def intersection(intervals):
        lower = max(item["lower"] for item in intervals)
        upper = min(item["upper"] for item in intervals)
        return {"lower": lower, "upper": upper} if lower <= upper else None

    calibration = intersection([prior, *calibration_offsets])
    joint = intersection([prior, *calibration_offsets, *withheld_offsets])
    for control in controls:
        if control["partition"] == "withheld":
            model = model_intervals[control["control_id"]]
            # Freeze predictions using calibration controls alone. The joint
            # intersection subsequently checks if one shift fits ALL the dates.
            prediction = (None if calibration is None else
                          {"lower": model["lower"] + calibration["lower"],
                           "upper": model["upper"] + calibration["upper"]})
            control["prediction_interval_canonical"] = prediction
            control["compatible"] = (prediction is not None and
                                     _overlap(control["observed_interval_canonical"], prediction))

    return {"prior": prior, "calibration_only": calibration, "all_controls": joint}


def verify_chronology_observations(
    value: Any, *, attachments: Mapping[str, bytes] | None = None,
) -> dict[str, Any]:
    """Recompute canonical dated-control predictions and chronology support."""
    value = _fields(value, {
        "format", "model", "time_axis", "calibration", "segments", "hiatuses",
        "dated_controls", "claim",
    }, "DATED_CHRONOLOGY_FIELDS")
    require(value["format"] == CHRONOLOGY_OBSERVATIONS_FORMAT, "DATED_CHRONOLOGY_FORMAT")
    model = _fields(value["model"], {
        "identity", "source_digest", "deposition_model_digest", "study_sampling",
    }, "DATED_MODEL_FIELDS")
    _text(model["identity"], "DATED_MODEL_IDENTITY")
    _digest(model["source_digest"], "DATED_MODEL_SOURCE")
    _digest(model["deposition_model_digest"], "DEPOSITION_MODEL_BINDING")
    require(model["study_sampling"] in {"actual", "hypothetical", "synthetic"}, "STUDY_SAMPLING")

    axis = _fields(value["time_axis"], {
        "convention_id", "canonical_meaning", "unit", "direction", "epoch_offset", "source_digest",
    }, "TIME_AXIS_FIELDS")
    _text(axis["convention_id"], "TIME_AXIS_CONVENTION")
    require(axis["canonical_meaning"] == "years-CE/v1", "TIME_AXIS_CANONICAL_MEANING")
    require(axis["unit"] in {"year", "kiloyear"}, "TIME_AXIS_UNIT")
    require(axis["direction"] in {"forward", "reverse"}, "TIME_AXIS_DIRECTION")
    _digest(axis["source_digest"], "TIME_AXIS_SOURCE")
    unit_scale = Fraction(1000) if axis["unit"] == "kiloyear" else Fraction(1)
    direction = Fraction(-1) if axis["direction"] == "reverse" else Fraction(1)
    epoch_offset = rational(axis["epoch_offset"])

    def canonical(raw: Fraction) -> Fraction:
        return raw * unit_scale * direction + epoch_offset

    def canonical_interval(raw: tuple[Fraction, Fraction]) -> dict[str, Fraction]:
        converted = [canonical(raw[0]), canonical(raw[1])]
        return {"lower": min(converted), "upper": max(converted)}

    calibration_keys = {"group", "shared_error", "source_digest"}
    common_offset = type(value["calibration"]) is dict and "offset_model" in value["calibration"]
    if common_offset:
        calibration_keys.add("offset_model")
    calibration = _fields(value["calibration"], calibration_keys, "DATED_CALIBRATION_FIELDS")
    if common_offset:
        require(calibration["offset_model"] == "common-additive/v1", "DATED_OFFSET_MODEL")
    calibration_group = _text(calibration["group"], "DATED_CALIBRATION_GROUP")
    shared_error = _nonnegative(calibration["shared_error"], "DATED_SHARED_CALIBRATION_ERROR") * unit_scale
    _digest(calibration["source_digest"], "DATED_CALIBRATION_SOURCE")

    raw_segments = value["segments"]
    require(type(raw_segments) is list and 1 <= len(raw_segments) <= _MAX_SEGMENTS,
            "RESOURCE_LIMIT" if type(raw_segments) is list and len(raw_segments) > _MAX_SEGMENTS
            else "AGE_DEPTH_SEGMENTS")
    segments = []
    segment_ids = set()
    for raw_segment in raw_segments:
        segment = _fields(raw_segment, {
            "segment_id", "depth_lower", "depth_upper", "time_at_lower", "time_at_upper",
            "interpolation_error", "calibration_group", "deposition_model_digest",
        }, "AGE_DEPTH_SEGMENT_FIELDS")
        segment_id = _text(segment["segment_id"], "AGE_DEPTH_SEGMENT_IDENTITY")
        require(segment_id not in segment_ids, "AGE_DEPTH_SEGMENT_IDENTITY")
        segment_ids.add(segment_id)
        require(segment["calibration_group"] == calibration_group, "DATED_SHARED_CALIBRATION_GROUP")
        _digest(segment["deposition_model_digest"], "DEPOSITION_MODEL_BINDING")
        require(segment["deposition_model_digest"] == model["deposition_model_digest"],
                "DEPOSITION_MODEL_BINDING")
        depth_lower, depth_upper = rational(segment["depth_lower"]), rational(segment["depth_upper"])
        require(depth_lower < depth_upper, "AGE_DEPTH_DEPTH_ORDER")
        time_lower, time_upper = canonical(rational(segment["time_at_lower"])), canonical(rational(segment["time_at_upper"]))
        require(time_lower > time_upper, "AGE_DEPTH_ORDER")
        segments.append({
            "segment_id": segment_id, "depth_lower": depth_lower, "depth_upper": depth_upper,
            "time_at_lower": time_lower, "time_at_upper": time_upper,
            "interpolation_error": _nonnegative(
                segment["interpolation_error"], "AGE_DEPTH_INTERPOLATION_ERROR") * unit_scale,
        })
    segments.sort(key=lambda item: item["depth_lower"])
    for previous, following in zip(segments, segments[1:]):
        require(previous["depth_upper"] <= following["depth_lower"], "AGE_DEPTH_OVERLAP")

    raw_hiatuses = value["hiatuses"]
    require(type(raw_hiatuses) is list and len(raw_hiatuses) <= _MAX_HIATUSES,
            "RESOURCE_LIMIT" if type(raw_hiatuses) is list and len(raw_hiatuses) > _MAX_HIATUSES
            else "HIATUS_FIELDS")
    hiatuses = []
    hiatus_ids = set()
    hiatus_depths = set()
    for raw_hiatus in raw_hiatuses:
        hiatus = _fields(raw_hiatus, {
            "hiatus_id", "depth", "time_before", "time_after", "source_digest",
            "deposition_model_digest",
        }, "HIATUS_FIELDS")
        hiatus_id = _text(hiatus["hiatus_id"], "HIATUS_IDENTITY")
        require(hiatus_id not in hiatus_ids, "HIATUS_IDENTITY")
        hiatus_ids.add(hiatus_id)
        _digest(hiatus["source_digest"], "HIATUS_SOURCE")
        require(hiatus["deposition_model_digest"] == model["deposition_model_digest"],
                "DEPOSITION_MODEL_BINDING")
        depth = rational(hiatus["depth"])
        time_before, time_after = canonical(rational(hiatus["time_before"])), canonical(rational(hiatus["time_after"]))
        require(time_before > time_after, "HIATUS_SUPPORT")
        require(depth not in hiatus_depths, "HIATUS_DEPTH")
        hiatus_depths.add(depth)
        matches = [(index, previous, following) for index, (previous, following)
                   in enumerate(zip(segments, segments[1:]))
                   if previous["depth_upper"] == depth and following["depth_lower"] == depth]
        require(len(matches) == 1, "HIATUS_BINDING")
        _, previous, following = matches[0]
        require(previous["time_at_upper"] == time_before and following["time_at_lower"] == time_after,
                "HIATUS_BINDING")
        hiatuses.append({
            "hiatus_id": hiatus_id, "depth": depth,
            "time_before": time_before, "time_after": time_after,
        })
    for previous, following in zip(segments, segments[1:]):
        if previous["depth_upper"] == following["depth_lower"]:
            continuous = previous["time_at_upper"] == following["time_at_lower"]
            require(continuous != (previous["depth_upper"] in hiatus_depths), "HIATUS_BINDING")

    raw_controls = value["dated_controls"]
    require(type(raw_controls) is list and 2 <= len(raw_controls) <= _MAX_CONTROLS,
            "RESOURCE_LIMIT" if type(raw_controls) is list and len(raw_controls) > _MAX_CONTROLS
            else "DATED_CONTROLS")
    controls = []
    model_intervals = {}
    control_ids = set()
    acquisition_partitions = {}
    attachment_partitions = {}
    partitions = set()
    for raw_control in raw_controls:
        require(type(raw_control) is dict, "DATED_CONTROL_FIELDS")
        has_attachment = "acquisition_attachment" in raw_control
        control = _fields({
            key: item for key, item in raw_control.items() if key != "acquisition_attachment"
        }, {
            "control_id", "depth", "age_interval", "partition", "dependence",
            "source_likelihood_digest", "source_digest", "calibration_group",
        }, "DATED_CONTROL_FIELDS")
        control_id = _text(control["control_id"], "DATED_CONTROL_IDENTITY")
        require(control_id not in control_ids, "DATED_CONTROL_IDENTITY")
        control_ids.add(control_id)
        require(control["partition"] in {"calibration", "withheld"}, "DATED_PARTITION")
        require(control["dependence"] in {"independent-of-candidate/v1", "tuned-to-candidate/v1"},
                "DATED_DEPENDENCE")
        if control["partition"] == "withheld":
            require(control["dependence"] == "independent-of-candidate/v1",
                    "CHRONOLOGY_TUNED_CONFIRMATION")
        _digest(control["source_likelihood_digest"], "DATED_SOURCE_LIKELIHOOD")
        _digest(control["source_digest"], "DATED_CONTROL_SOURCE")
        require(control["calibration_group"] == calibration_group, "DATED_SHARED_CALIBRATION_GROUP")
        depth = rational(control["depth"])
        require(depth not in hiatus_depths, "DATED_CONTROL_HIATUS")
        candidates = [segment for segment in segments
                      if segment["depth_lower"] <= depth <= segment["depth_upper"]]
        require(candidates, "DATED_CONTROL_SUPPORT")
        predictions = []
        for segment in candidates:
            fraction = ((depth - segment["depth_lower"])
                        / (segment["depth_upper"] - segment["depth_lower"]))
            center = (segment["time_at_lower"]
                      + fraction * (segment["time_at_upper"] - segment["time_at_lower"]))
            error = segment["interpolation_error"]
            predictions.append({"lower": center - error, "upper": center + error})
        # At a continuous segment boundary both centers agree and the local
        # intervals are nested. Controls at discontinuities are rejected above.
        local = {"lower": min(item["lower"] for item in predictions),
                 "upper": max(item["upper"] for item in predictions)}
        model_intervals[control_id] = local
        prediction = {"lower": local["lower"] - shared_error, "upper": local["upper"] + shared_error}
        observed = canonical_interval(_raw_interval(control["age_interval"], "DATED_AGE_INTERVAL"))
        if has_attachment:
            content_identities = _canonical_acquisition_attachment(
                raw_control["acquisition_attachment"], attachments,
                "DATED_CONTROL_ACQUISITION_ATTACHMENT",
                {"format": "scicert-dated-control-measurement/1", "time_axis": axis,
                 **{key: control[key] for key in ("control_id", "depth", "age_interval", "calibration_group")}},
            )
            for content_digest in content_identities:
                if content_digest in attachment_partitions:
                    previous_partition, previous_id = attachment_partitions[content_digest]
                    require(previous_partition == control["partition"],
                            "DATED_CONTROL_ATTACHMENT_LEAKAGE",
                            "identical canonical acquisition attachment across partitions: "
                            f"{previous_id!r} ({previous_partition}) and {control_id!r} "
                            f"({control['partition']})", f"/dated_controls/{len(controls)}")
                else:
                    attachment_partitions[content_digest] = (control["partition"], control_id)
        # Control/source/likelihood identifiers and partition/dependence declarations are labels,
        # not acquisition content. Canonical values make equivalent axis representations collide.
        acquisition = (depth, observed["lower"], observed["upper"])
        if acquisition in acquisition_partitions:
            previous_partition, previous_id = acquisition_partitions[acquisition]
            require(previous_partition == control["partition"], "DATED_CONTROL_CONTENT_LEAKAGE",
                    "identical depth and canonical age interval across partitions: "
                    f"{previous_id!r} ({previous_partition}) and {control_id!r} "
                    f"({control['partition']})", f"/dated_controls/{len(controls)}")
        else:
            acquisition_partitions[acquisition] = (control["partition"], control_id)
        controls.append({
            "control_id": control_id, "depth": depth, "partition": control["partition"],
            **({"acquisition_content_digests": list(content_identities)} if has_attachment else {}),
            **({"measurement_values_replayed": True}
               if has_attachment and raw_control["acquisition_attachment"]["representation"] == MEASUREMENT_RECORD else {}),
            "dependence": control["dependence"],
            "source_likelihood_digest": control["source_likelihood_digest"],
            "source_digest": control["source_digest"],
            "observed_interval_canonical": observed,
            "prediction_interval_canonical": prediction,
            "compatible": _overlap(observed, prediction),
        })
        partitions.add(control["partition"])
    require(partitions == {"calibration", "withheld"}, "DATED_HELD_OUT_PARTITIONS")

    offset_support = (_apply_common_offset(controls, model_intervals, shared_error)
                      if common_offset else None)
    claim = _fields(value["claim"], {
        "segment_support", "hiatus_support", "withheld_predictions", "all_controls_compatible",
    }, "DATED_CLAIM_FIELDS")
    segment_support = _interval_map(claim["segment_support"], segment_ids, "DATED_SEGMENT_CLAIMS")
    for segment in segments:
        submitted = _fields(segment_support[segment["segment_id"]], {
            "time_at_lower", "time_at_upper", "interpolation_error",
        }, "DATED_SEGMENT_SUPPORT")
        require(rational(submitted["time_at_lower"]) == segment["time_at_lower"]
                and rational(submitted["time_at_upper"]) == segment["time_at_upper"]
                and rational(submitted["interpolation_error"]) == segment["interpolation_error"],
                "DATED_SEGMENT_SUPPORT")
    hiatus_support = _interval_map(claim["hiatus_support"], hiatus_ids, "DATED_HIATUS_CLAIMS")
    for hiatus in hiatuses:
        submitted = _fields(hiatus_support[hiatus["hiatus_id"]], {"time_before", "time_after"},
                            "DATED_HIATUS_SUPPORT")
        require(rational(submitted["time_before"]) == hiatus["time_before"]
                and rational(submitted["time_after"]) == hiatus["time_after"],
                "DATED_HIATUS_SUPPORT")
    withheld_ids = {control["control_id"] for control in controls if control["partition"] == "withheld"}
    withheld_claims = _interval_map(claim["withheld_predictions"], withheld_ids,
                                    "DATED_WITHHELD_CLAIMS")
    for control in controls:
        if control["partition"] != "withheld":
            continue
        expected = control["prediction_interval_canonical"]
        submitted = withheld_claims[control["control_id"]]
        if expected is None:
            require(submitted is None, "DATED_WITHHELD_PREDICTION")
            continue
        require(_raw_interval(submitted, "DATED_WITHHELD_PREDICTION")
                == (expected["lower"], expected["upper"]), "DATED_WITHHELD_PREDICTION")
    all_compatible = (offset_support["all_controls"] is not None if common_offset
                      else all(control["compatible"] for control in controls))
    require(claim["all_controls_compatible"] is all_compatible, "DATED_COMPATIBILITY_CLAIM")

    return {
        "status": "OPEN",
        "resolution": "SOURCE_PREMISES_REQUIRED" if all_compatible else "OBSERVATION_CONTRADICTION",
        "scheme": "dated-control-piecewise-age-depth-support/v1",
        "model_identity": model["identity"],
        "study_sampling": model["study_sampling"],
        "deposition_model_digest": model["deposition_model_digest"],
        "time_axis": {
            "convention_id": axis["convention_id"], "canonical_meaning": axis["canonical_meaning"],
            "unit": axis["unit"], "direction": axis["direction"], "epoch_offset": epoch_offset,
        },
        "calibration_group": calibration_group,
        "shared_calibration_error_canonical": shared_error,
        "compatibility_scope": ("common-additive/v1" if common_offset else "individual-interval-overlap/v1"),
        **({"canonical_year_offset_support": offset_support,
            "calibration_source_digest": calibration["source_digest"]} if common_offset else {}),
        "segment_support": segments,
        "hiatus_support": hiatuses,
        "dated_controls": controls,
        "withheld_prediction_count": len(withheld_ids),
        "all_controls_compatible": all_compatible,
        "source_likelihoods_retained": True,
        "admissible_interval_support_preserved": True,
        "posterior_replaced_by_mean_ages": False,
        "ordering_conditional_on_registered_deposition_model": True,
        "withheld_dates_independent_of_candidate": True,
        "independent_validation_credit_for_tuned_dates": False,
        "actual_study_sampling_established": False,
        "empirical_physical_validation_established": False,
        "native_profile_replay_established": False,
        "qualification_status": "NOT_QUALIFIED",
        "resource_profile": {
            "maximum_controls": _MAX_CONTROLS, "maximum_segments": _MAX_SEGMENTS,
            "maximum_hiatuses": _MAX_HIATUSES, "rational_input_max_bits": 4096,
        },
    }
