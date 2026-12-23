"""Expose a fitted depositional horizon as source-bound depth and nominal-age targets."""
from collections.abc import Mapping
from fractions import Fraction

from scicert.core.codec import decode, digest, raw_digest
from scicert.core.errors import require
from scicert.core.temporal_frames import SUPPORT_FORMAT, bp1950_time_axis, ce_time_axis, convert_support, temporal_support
from . import joint_chronology as dates


REQUEST = "scicert-dated-horizon-support/1"
RESULT = "scicert-dated-horizon-support-result/1"


def _support(binding, kind, interval, axis):
    model, dimension = ("non-temporal", [1,0,0,0,0,0,0]) if kind == "depth" else ("coordinate-time", [0,0,1,0,0,0,0])
    return temporal_support({"format": SUPPORT_FORMAT, "id": binding, "model": model, "kind": kind,
                             "dimension": dimension, "scale": "1/1", "axis": axis, "proper_time": None, "unit": None,
                             "support": {"lower": interval[0], "upper": interval[1]}})


def _record(value):
    return {**value.to_dict(), "identity": value.identity, "canonical_support": value.canonical_support}


def evaluate(request, *, adopted_digest, attachments):
    """Project every fitted mode separately and convert each interval using the common time types."""
    require(type(request) is bytes and raw_digest(request) == adopted_digest, "DATED_HORIZON_PIN")
    require(isinstance(attachments, Mapping), "DATED_HORIZON_ORIGINAL")
    q = decode(request, dates.LIMITS)
    dates._fields(q, ("format", "chronology", "event", "axis"))
    charts = {"calendar-year-BP1950": bp1950_time_axis(), "calendar-kyr-BP1950": bp1950_time_axis(unit="kiloyear"),
              "year-CE": ce_time_axis()}
    require(q["format"] == REQUEST and type(q["axis"]) is str and q["axis"] in charts, "DATED_HORIZON_AXIS")
    event = dates._id(q["event"])

    def original(key):
        require(type(key) is str, "DATED_HORIZON_ORIGINAL")
        blob = attachments.get(key)
        require(type(blob) is bytes and len(blob) <= dates.LIMITS.bytes and raw_digest(blob) == key, "DATED_HORIZON_ORIGINAL")
        return blob

    chron_raw = original(q["chronology"])
    doc = decode(chron_raw, dates.LIMITS)
    require(type(doc) is dict and type(doc.get("controls")) is list and all(type(r) is dict for r in doc["controls"]),
            "DATED_HORIZON_CHRONOLOGY")
    keys = [doc.get("model"), doc.get("calibration"), *(r.get("source") for r in doc["controls"])]
    result = dates.evaluate_joint_chronology(chron_raw, adopted_digest=q["chronology"], attachments={k:original(k) for k in keys})
    locations = {row["id"]:row for row in doc["events"]}
    require(event in locations, "DATED_HORIZON_EVENT")
    location = locations[event]
    identifier = digest({"chronology":q["chronology"], "location":location})
    depth = _support(identifier, "depth", [location["depth"]]*2, None)
    histories = {}
    for history, report in result["histories"].items():
        binding = digest({"horizon":identifier, "history":history})
        parts = []
        for interval in report["events"][event]["intervals"]:
            age = _support(binding, "nominal-age", interval, charts["calendar-year-BP1950"])
            parts.append(_record(convert_support(age, charts[q["axis"]])))
        histories[history] = sorted(parts, key=lambda part: Fraction(part["support"]["lower"]))
    return {"format":RESULT, "request":adopted_digest, "chronology":q["chronology"], "event":event,
            "section":location["section"], "side":location["side"], "depth_axis":"metre-positive-down",
            "depth":_record(depth), "age_axis":q["axis"], "nominal_age_by_history":histories,
            "conditioning":"fit-dated-controls-only", "fit_compatible_histories":result["fit_compatible_histories"],
            "physical_state_established":False, "empirical_confirmation_established":False}
