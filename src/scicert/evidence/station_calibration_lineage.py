"""Paired monthly temperature originals for signed interval calibration.

The host signs the station identifiers, source columns, degree Celsius or
kelvin chart and first-of-month record assignments. The neutral format
uses distinct release and checkpoint versions so historical project
requests cannot be reinterpreted as general station data.
"""

import csv
from fractions import Fraction
import io
import re

from ..core.codec import canonical, decode, raw_digest
from ..core.errors import VerificationError, require
from ..language.v1.affine import point_chart
from ..language.v1.types import unit_info
from ..numerics.rational import format_q
from .geolean_handoff_common import LIMITS, fields
from .workload_measurement import _digest, _id


RELEASE = "scicert-validation-measurement-release/3"
MODEL = "scicert-station-fit-checkpoint-model/2"
_CODE = "VALIDATION_PROVENANCE_STATION_CALIBRATION"
_MONTH = re.compile(r"[0-9]{4}-(?:0[1-9]|1[0-2])-01")
_DECIMAL = re.compile(r"-?(?:[0-9]+\.[0-9]*|\.[0-9]+)")
_MAX_STATION_ROWS = 24
_ORIGINAL_LIMIT = 256 * 1024
_MODEL_ROLES = ("source", "fit_request", "source_manifest", "calibration_selection", "features")
_TARGET_FIELDS = ("date", "partition", "study", "series", "regime", "unit", "operator_sha256", "calibration_sha256")


def _month(value):
    return type(value) is str and _MONTH.fullmatch(value) and 1900 <= int(value[:4]) <= 2100


def kelvin_dimension():
    return list(unit_info("K")[0])


def _reference(value, code):
    fields(value, ("sha256", "bytes"), code)
    require(_digest(value["sha256"]) and type(value["bytes"]) is int
            and 0 < value["bytes"] <= _ORIGINAL_LIMIT, code)
    return value["sha256"]


def _inputs(value):
    code = _CODE + "_ORIGINAL"
    require(type(value) is dict and len(value) == 2 and all(map(_id, value)), code)
    sessions, pins = set(), set()
    for item in value.values():
        fields(item, ("session", "original", "time_column", "temperature_column", "unit"), code)
        require(_id(item["session"]) and item["session"] not in sessions, code)
        sessions.add(item["session"])
        pin = _reference(item["original"], code)
        require(pin not in pins, code)
        pins.add(pin)
        require(item["unit"] in ("degC", "K")
                and all(type(item[key]) is str and 0 < len(item[key]) <= 128
                        for key in ("time_column", "temperature_column"))
                and item["time_column"] != item["temperature_column"], code)
    return value


def station_fit_selection(value, *, source, upstream, observation_ids):
    """Bind signed labels, columns and time support before touching raw records."""
    selected = fields(value, ("inputs", "rows"), _CODE)
    inputs = _inputs(selected["inputs"])
    normalized = _reference(source, _CODE + "_ORIGINAL")
    for role in inputs.values():
        require(role["original"] in upstream and role["original"]["sha256"] != normalized,
                _CODE + "_ORIGINAL")
    rows = fields(selected["rows"], observation_ids, _CODE)
    require(2 <= len(rows) <= len(inputs) * _MAX_STATION_ROWS, _CODE + "_ROW")
    by_station = {name: set() for name in inputs}
    for entry in rows.values():
        fields(entry, ("station", "month"), _CODE)
        station, month = entry["station"], entry["month"]
        require(type(station) is str and station in inputs and _month(month)
                and month not in by_station[station], _CODE + "_ROW")
        by_station[station].add(month)
    require(all(0 < len(months) <= _MAX_STATION_ROWS for months in by_station.values()), _CODE + "_ROW")
    return selected


def _csv_rows(reference, original, maximum):
    code = _CODE + "_RAW"
    expected = _reference(reference, code)
    pin, raw = original(reference)
    require(type(raw) is bytes and len(raw) == reference["bytes"] and pin == expected == raw_digest(raw), code)
    try:
        text = raw.decode("utf-8", errors="strict")
        require(not text.startswith("\ufeff"), code)
        reader = csv.DictReader(io.StringIO(text, newline=""), strict=True)
        names = reader.fieldnames
        require(names and len(names) <= 128 and len(names) == len(set(names)) and all(names), code)
        rows = []
        for row in reader:
            require(len(rows) < maximum and row.keys() == set(names)
                    and all(type(cell) is str and len(cell) <= 4096 for cell in row.values()), code)
            rows.append(row)
    except (csv.Error, UnicodeError) as error:
        raise VerificationError(code) from error
    require(rows, code)
    return names, rows


def _decimal(value, code):
    # Limit decimal construction before converting untrusted cells to exact rationals.
    require(type(value) is str and len(value) <= 128 and _DECIMAL.fullmatch(value), code)
    return Fraction(value)


def verify_station_projection(selected, source, observations, *, original):
    """Reconstruct exact absolute temperatures from the signed calibration sources."""
    inputs = _inputs(fields(selected, ("inputs", "rows"), _CODE)["inputs"])
    require(type(observations) is list and all(type(row) is dict for row in observations), _CODE + "_ROW")
    ids = [observation.get("id") for observation in observations]
    require(all(type(key) is str and key for key in ids) and len(set(ids)) == len(ids), _CODE + "_ROW")
    station_fit_selection(selected, source=source, upstream=[item["original"] for item in inputs.values()],
                          observation_ids=ids)
    raw = {}
    for station, item in inputs.items():
        names, rows = _csv_rows(item["original"], original, _MAX_STATION_ROWS)
        time, column = item["time_column"], item["temperature_column"]
        require({time, column} <= set(names), _CODE + "_RAW")
        _, scale, offset = point_chart(item["unit"])
        cells = {}
        for row in rows:
            month = row[time]
            require(_month(month) and month not in cells, _CODE + "_RAW")
            temperature = _decimal(row[column], _CODE + "_RAW") * scale + offset
            require(temperature >= 0, _CODE + "_RAW")
            cells[month] = temperature
        raw[station] = cells

    normalized_pin = source["sha256"]
    names, rows = _csv_rows(source, original, len(ids))
    locator_keys = {"row_key_column", "row_key", "partition_column", "censoring_column",
                    "missing_data_column", "observed_lower_column", "observed_upper_column"}
    locators = [row.get("source_row") for row in observations]
    require(all(type(locator) is dict and locator_keys <= locator.keys()
                and all(type(locator[key]) is str and locator[key] for key in locator_keys)
                for locator in locators), _CODE + "_PROJECTED")
    key_names = {locator["row_key_column"] for locator in locators}
    require(len(key_names) == 1 and key_names <= set(names) and len(rows) == len(locators), _CODE + "_PROJECTED")
    key_name = next(iter(key_names))
    indexed = {row[key_name]: row for row in rows}
    require(len(indexed) == len(rows) and indexed.keys() == {locator["row_key"] for locator in locators},
            _CODE + "_PROJECTED")
    checked = {}
    for observation in observations:
        require(observation.get("format") == "scicert-public-observation/0.2"
                and observation.get("partition") == "calibration"
                and observation.get("source_digest") == normalized_pin and observation.get("unit") == kelvin_dimension(),
                _CODE + "_PROJECTED")
        identifier = observation["id"]
        locator = observation["source_row"]
        assigned = selected["rows"][identifier]
        month, station = assigned["month"], assigned["station"]
        value = raw[station].get(month)
        row = indexed[locator["row_key"]]
        require(value is not None and row.get(locator["partition_column"]) == "calibration"
                and row.get(locator["censoring_column"]) == row.get(locator["missing_data_column"]) == "none"
                and all(_decimal(row.get(locator[field]), _CODE + "_PROJECTED") == value
                        for field in ("observed_lower_column", "observed_upper_column")), _CODE + "_PROJECTED")
        checked[identifier] = {**assigned, "observed_K": format_q(value), "normalized_row": locator["row_key"]}
    return {"inputs": selected["inputs"], "normalized_source_sha256": normalized_pin, "observations": checked}


def _model(value, inputs):
    code = _CODE + "_MODEL"
    fields(value, ("format", "originals", "inputs", "targets"), code)
    require(value["format"] == MODEL and _inputs(value["inputs"]) == inputs, code)
    originals = fields(value["originals"], _MODEL_ROLES, code)
    pins = [_reference(ref, code) for ref in originals.values()]
    pins.extend(item["original"]["sha256"] for item in inputs.values())
    require(len(set(pins)) == len(pins), code)
    targets = value["targets"]
    require(type(targets) is dict and 0 < len(targets) <= _MAX_STATION_ROWS and all(map(_id, targets)), code)
    for target in targets.values():
        fields(target, _TARGET_FIELDS, code)
        require(_month(target["date"]) and target["partition"] in ("validation", "replication")
                and target["unit"] == "K" and all(_id(target[name]) for name in ("study", "series", "regime"))
                and all(_digest(target[name]) for name in ("operator_sha256", "calibration_sha256")), code)
    return set(pins)


def station_checkpoint_model(*, originals, inputs, targets):
    """Create canonical host selection bytes from inventoried roles and signed station inputs."""
    value = dict(format=MODEL, originals=originals, inputs=inputs, targets=targets)
    _model(value, _inputs(inputs))
    return canonical(value, LIMITS)


def station_checkpoint_input(model_raw, station_fit, predictions):
    """Reconstruct a measured producer input and match the declared prediction targets."""
    code = _CODE + "_MODEL"
    from .interval_checkpoint_execution import INPUT

    require(type(station_fit) is dict, code)
    value = decode(model_raw, LIMITS)
    require(model_raw == canonical(value, LIMITS), code)
    inputs = _inputs(station_fit.get("inputs"))
    pins = _model(value, inputs)
    model_pin = raw_digest(model_raw)
    require(model_pin not in pins, code)
    targets = value["targets"]
    require(type(predictions) is dict and predictions.keys() == targets.keys(), code)
    for name, target in targets.items():
        prediction = predictions[name]
        expected = {key: val for key, val in target.items() if key != "date"}
        require(type(prediction) is dict and "model_output" in prediction
                and {key: val for key, val in prediction.items() if key != "model_output"} == expected, code)
    return canonical({
        "format": INPUT, "model_sha256": model_pin,
        "calibration_sources": {row["session"]: row["original"]["sha256"] for row in inputs.values()},
    }, LIMITS)
