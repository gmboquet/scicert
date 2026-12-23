"""Bind conditional age-depth results to a caller-selected chronology and dated originals."""
from collections.abc import Mapping

from ..core.budget import Budget
from ..core.codec import canonical, decode, raw_digest
from ..core.errors import require
from ..numerics.rational import format_q
from .chronology_observations import verify_chronology_observations
from .geolean_handoff_common import LIMITS, fields, original_reader, verify_source_index


REQUEST_FORMAT = "scicert-registered-dated-controls-request/1"
_PREFIX = "REGISTERED_DATED_CONTROLS"


def _check_record(original, reference, format_id, interpretation, code):
    expected = {"format": format_id, **interpretation}
    observed = decode(original(reference), LIMITS)
    require(canonical(observed, LIMITS) == canonical(expected, LIMITS), code)


def _band(value):
    return {key: format_q(endpoint) for key, endpoint in value.items()}


def _check_dates(original, controls, roster, group):
    code = _PREFIX + "_DATES"
    fields(roster, (row["control_id"] for row in controls), code)
    used = {}
    for row in controls:
        name, partition = row["control_id"], row["partition"]
        entry = fields(roster[name], ("measurement", "likelihood"), code)
        measurement, likelihood = entry["measurement"], entry["likelihood"]
        _check_record(original, measurement, "scicert-canonical-dated-measurement/1", {
            "control_id": name,
            "depth": format_q(row["depth"]),
            "age_interval_ce_years": _band(row["observed_interval_canonical"]),
            "calibration_group": group,
            "partition": partition,
            "dependence": row["dependence"],
            "likelihood_sha256": row["source_likelihood_digest"],
        }, code)
        original(likelihood)
        require((measurement["sha256"], likelihood["sha256"]) ==
                (row["source_digest"], row["source_likelihood_digest"]), code)
        require(measurement["sha256"] != likelihood["sha256"], code)
        for reference in (measurement, likelihood):
            pin = reference["sha256"]
            require(used.setdefault(pin, partition) == partition, _PREFIX + "_CROSS_PARTITION")


def verify_registered_dated_controls(value, *, request, attachments, budget=None):
    """Verify dated originals for the bounded piecewise in-situ chronology profile."""
    code = _PREFIX + "_REQUEST"
    require(type(request) is bytes and isinstance(attachments, Mapping), code)
    budget = budget or Budget(LIMITS)
    selected = fields(decode(request, LIMITS),
                      ("format", "model", "deposition", "axis", "calibration", "hiatuses", "controls"), code)
    require(selected["format"] == REQUEST_FORMAT, code)
    request_pin = raw_digest(request)
    read = original_reader(attachments.__getitem__, {request_pin}, prefix=_PREFIX)

    def original(reference):
        return read(verify_source_index(reference, read, budget, prefix=_PREFIX), LIMITS.bytes)

    result = verify_chronology_observations(value, attachments=attachments)
    require(result["compatibility_scope"] == "common-additive/v1", _PREFIX + "_CALIBRATION")
    model, axis, calibration = value["model"], value["time_axis"], value["calibration"]
    _check_record(original, selected["model"], "scicert-dated-section-model/1",
                  {key: model[key] for key in ("identity", "deposition_model_digest", "study_sampling")},
                  _PREFIX + "_MODEL")
    _check_record(original, selected["axis"], "scicert-dated-coordinate-axis/1",
                  {key: definition for key, definition in axis.items() if key != "source_digest"},
                  _PREFIX + "_AXIS")
    _check_record(original, selected["calibration"], "scicert-dated-shared-calibration/1", {
        "group": result["calibration_group"],
        "offset_model": result["compatibility_scope"],
        "shared_error_years": format_q(result["shared_calibration_error_canonical"]),
    }, _PREFIX + "_CALIBRATION")
    require((selected["model"]["sha256"], selected["axis"]["sha256"], selected["calibration"]["sha256"]) ==
            (model["source_digest"], axis["source_digest"], calibration["source_digest"]), code)

    _check_record(original, selected["deposition"], "scicert-dated-deposition-model/1", {
        "mode": "piecewise-in-situ/v1",
        "section": model["identity"],
        "segments": [{key: value if key == "segment_id" else format_q(value) for key, value in row.items()}
                     for row in result["segment_support"]],
        "hiatuses": [row["hiatus_id"] for row in result["hiatus_support"]],
    }, _PREFIX + "_DEPOSITION")
    require(selected["deposition"]["sha256"] == model["deposition_model_digest"], _PREFIX + "_DEPOSITION")
    hiatus_pins = {row["hiatus_id"]: row["source_digest"] for row in value["hiatuses"]}
    fields(selected["hiatuses"], hiatus_pins, _PREFIX + "_HIATUS")
    for row in result["hiatus_support"]:
        name = row["hiatus_id"]
        reference = selected["hiatuses"][name]
        _check_record(original, reference, "scicert-dated-hiatus/1", {
            "hiatus_id": name,
            "deposition_model_digest": selected["deposition"]["sha256"],
            "depth": format_q(row["depth"]),
            "time_before_ce_years": format_q(row["time_before"]),
            "time_after_ce_years": format_q(row["time_after"]),
        }, _PREFIX + "_HIATUS")
        require(reference["sha256"] == hiatus_pins[name], _PREFIX + "_HIATUS")

    _check_dates(original, result["dated_controls"], selected["controls"], result["calibration_group"])
    return {**result, "registered_request_sha256": request_pin, "original_dated_likelihood_bytes_checked": True,
            "original_axis_sha256": selected["axis"]["sha256"],
            "original_calibration_sha256": selected["calibration"]["sha256"]}
