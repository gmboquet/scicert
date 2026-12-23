"""Bracket observations with measured control epochs and bound changes of instrument bias."""
from bisect import bisect_left
from fractions import Fraction
import re

from ..core.codec import canonical, decode, raw_digest
from ..core.errors import require
from ..numerics.rational import format_q

RULE = "bracketed-calibration-epochs/v1"
TIME = "acquired_at_unix_s"
EPOCH = "calibration_epoch"


def timestamp(cell):
    require(type(cell) is str and re.fullmatch(r"0|-?[1-9][0-9]{0,18}", cell), "CALIBRATION_ACQUISITION_TIME")
    when = int(cell)
    require(-(2**63) <= when < 2**63, "CALIBRATION_ACQUISITION_TIME")
    return when


def summarize(controls, maximum):
    """Each epoch has one shared bias. Different epochs can take independent values."""
    buckets = {}
    for name, when, low, high in controls:
        require(type(name) is str and 0 < len(name) <= 128 and name.strip() == name, "CALIBRATION_EPOCH_LABEL")
        if name in buckets:
            start, end, lower, upper, count = buckets[name]
            buckets[name] = min(start, when), max(end, when), max(lower, low), min(upper, high), count + 1
        else:
            buckets[name] = when, when, low, high, 1
    ordered = sorted(buckets.items(), key=lambda pair: pair[1][0])
    require(len(ordered) >= 2, "CALIBRATION_DRIFT_EPOCHS")
    epochs = []
    for name, (start, end, low, high, count) in ordered:
        require(start < end and (not epochs or epochs[-1]["end"] < start), "CALIBRATION_EPOCH_BRACKETS")
        require(low <= high, "PROMOTION_CALIBRATION_INCONSISTENT")
        epochs.append({"epoch": name, "start": start, "end": end, "lower": format_q(low),
                       "upper": format_q(high), "standard_count": count})
    bands = [(low, high) for _, (_, _, low, high, _) in ordered]
    least_change = max(Fraction(0), max(low for low, _ in bands) - min(high for _, high in bands))
    smallest_low, largest_high = bands[0]
    most_change = Fraction(0)
    for low, high in bands[1:]:
        # The two endpoint choices must come from distinct epochs.
        most_change = max(most_change, high - smallest_low, largest_high - low)
        smallest_low = min(low, smallest_low)
        largest_high = max(high, largest_high)
    status = "UNRESOLVED"
    if most_change <= maximum:
        status = "WITHIN_LIMIT"
    elif least_change > maximum:
        status = "EXCEEDS_LIMIT"
    return {"epochs": epochs, "maximum_change": format_q(maximum), "observed_change_bounds": {
        "lower": format_q(least_change), "upper": format_q(most_change)}, "drift_status": status}


def locate(device, when):
    epochs = device["epochs"]
    i = bisect_left(epochs, when, key=lambda epoch: epoch["end"])
    require(i < len(epochs) and epochs[i]["start"] <= when, "CALIBRATION_TIME_OUTSIDE_CONTROLS")
    return epochs[i]


def correction_key(group, epoch):
    return raw_digest(canonical({"instrument_group": group, "calibration_epoch": epoch}))


def check_recorded_by(device, cutoff):
    if "epochs" in device:
        require(device["epochs"][-1]["end"] <= cutoff, "CALIBRATION_CONTROL_AFTER_COMMITMENT")


def fit_clock(raw, source, locator_column, group):
    doc = decode(raw)
    require(type(doc) is dict and doc.keys() == {"format", "source", "locator_column", "instrument_group", "times"}
            and doc["format"] == "scicert-fit-acquisition-clock/1" and doc["source"] == source
            and doc["locator_column"] == locator_column and doc["instrument_group"] == group
            and type(doc["times"]) is dict and bool(doc["times"]), "CALIBRATED_FIT_CLOCK")
    return {row: timestamp(cell) for row, cell in doc["times"].items()}
