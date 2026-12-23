"""Observation evidence with original-byte and operator/calibration bindings."""
from __future__ import annotations

import csv
import io
import re
from fractions import Fraction
from typing import Any, Mapping

from ..core.codec import decode, raw_digest
from ..core.errors import VerificationError, require
from ..numerics.rational import format_q, rational


def _fields(value: Any, names: set[str], code: str = "OBSERVATION_FIELDS") -> dict[str, Any]:
    require(type(value) is dict and set(value) == names, code)
    return value


def _digest(value: Any, code: str) -> str:
    require(type(value) is str and re.fullmatch(r"sha256:[0-9a-f]{64}", value) is not None, code)
    return value


def _unit(value: Any) -> list[int]:
    require(type(value) is list and len(value) == 7 and
            all(type(exponent) is int for exponent in value), "MEASUREMENT_UNIT")
    return value


def _attachment(attachments: Mapping[str, bytes] | None, digest: str, code: str) -> bytes:
    require(isinstance(attachments, Mapping), "MEASUREMENT_ATTACHMENTS_REQUIRED")
    raw = attachments.get(digest)
    require(type(raw) is bytes, code)
    require(raw_digest(raw) == digest, "MEASUREMENT_SOURCE_BYTE_BINDING")
    return raw


def _decimal(cell: Any, code: str = "MEASUREMENT_SOURCE_CELL") -> str:
    require(type(cell) is str and cell.count(".") == 1 and
            cell.removeprefix("-").replace(".", "").isdigit(), code)
    return cell


def _csv_record(raw: bytes, locator: Any) -> tuple[dict[str, str], list[str], int]:
    """Locate an original row and its zero-based index among parsed records."""
    locator = _fields(locator, {"row_key_column", "row_key"},
                      "MEASUREMENT_SOURCE_LOCATOR_FIELDS")
    require(all(type(locator[key]) is str and locator[key] for key in locator),
            "MEASUREMENT_SOURCE_LOCATOR")
    try:
        text = raw.decode("utf-8", errors="strict")
    except UnicodeError as error:
        raise VerificationError("MEASUREMENT_SOURCE_UTF8") from error
    require(not text.startswith("\ufeff"), "MEASUREMENT_SOURCE_UTF8")
    reader = csv.DictReader(io.StringIO(text, newline=""))
    require(reader.fieldnames is not None and
            len(reader.fieldnames) == len(set(reader.fieldnames)) and
            locator["row_key_column"] in reader.fieldnames, "MEASUREMENT_SOURCE_COLUMNS")
    match = None
    for index, row in enumerate(reader):
        if row.get(locator["row_key_column"]) == locator["row_key"]:
            require(match is None, "MEASUREMENT_SOURCE_ROW")
            match = row, reader.fieldnames, index
    require(match is not None, "MEASUREMENT_SOURCE_ROW")
    return match


def _csv_row(raw: bytes, locator: Any) -> tuple[dict[str, str], list[str]]:
    row, columns, _ = _csv_record(raw, locator)
    return row, columns


def _csv_cell(raw: bytes, locator: Any) -> str:
    locator = _fields(locator, {"row_key_column", "row_key", "column"},
                      "MEASUREMENT_SOURCE_LOCATOR_FIELDS")
    row, columns = _csv_row(raw, {
        "row_key_column": locator["row_key_column"], "row_key": locator["row_key"],
    })
    require(locator["column"] in columns, "MEASUREMENT_SOURCE_COLUMNS")
    return _decimal(row.get(locator["column"]))


def _calibration_binding(
    raw: bytes, *, study: str, operator_digest: str, unit: list[int],
    scale: Fraction, offset: Fraction, attachments: Mapping[str, bytes] | None,
) -> dict[str, Any]:
    """Bind legacy adoption or recompute a two-point public calibration fit."""
    record = decode(raw)
    if type(record) is dict and record.get("format") == "scicert-observation-calibration/0.2":
        calibration = _fields(record, {
            "format", "study", "source_digest", "row_key_column", "observed_column",
            "model_output_column", "calibration_rows", "operator_digest", "unit",
            "method", "partition", "status",
        }, "MEASUREMENT_CALIBRATION_FIELDS")
        require(calibration["study"] == study and
                calibration["operator_digest"] == operator_digest and
                calibration["unit"] == unit, "MEASUREMENT_CALIBRATION_BINDING")
        require(calibration["method"] == "two-point-affine/v1" and
                calibration["partition"] == "calibration" and
                calibration["status"] == "adopted", "MEASUREMENT_CALIBRATION_ADOPTION")
        source_digest = _digest(calibration["source_digest"], "MEASUREMENT_CALIBRATION_SOURCE")
        source_raw = _attachment(
            attachments, source_digest, "MEASUREMENT_CALIBRATION_SOURCE_ATTACHMENT_REQUIRED")
        for key in ("row_key_column", "observed_column", "model_output_column"):
            require(type(calibration[key]) is str and calibration[key],
                    "MEASUREMENT_CALIBRATION_COLUMNS")
        rows = calibration["calibration_rows"]
        require(type(rows) is list and len(rows) == 2 and
                all(type(row) is str and row for row in rows) and rows[0] != rows[1],
                "MEASUREMENT_CALIBRATION_ROWS")
        pairs = []
        for row_key in rows:
            base = {"row_key_column": calibration["row_key_column"], "row_key": row_key}
            observed = Fraction(_csv_cell(source_raw, {
                **base, "column": calibration["observed_column"]}))
            model_output = Fraction(_csv_cell(source_raw, {
                **base, "column": calibration["model_output_column"]}))
            pairs.append((model_output, observed))
        (x0, y0), (x1, y1) = pairs
        require(x0 != x1, "MEASUREMENT_CALIBRATION_DEGENERATE")
        fitted_scale = (y1 - y0) / (x1 - x0)
        fitted_offset = y0 - fitted_scale * x0
        require(fitted_scale != 0 and fitted_scale == scale and fitted_offset == offset,
                "MEASUREMENT_CALIBRATION_OPERATOR")
        return {
            "format": calibration["format"],
            "source_digest": source_digest,
            "row_key_column": calibration["row_key_column"],
            "row_keys": rows,
            "fitted_scale": format_q(fitted_scale),
            "fitted_offset": format_q(fitted_offset),
        }

    calibration = _fields(record, {
        "format", "study", "operator_digest", "unit", "method", "partition", "status",
    }, "MEASUREMENT_CALIBRATION_FIELDS")
    require(calibration["format"] == "scicert-observation-calibration/0.1",
            "MEASUREMENT_CALIBRATION_FORMAT")
    require(calibration["study"] == study and
            calibration["operator_digest"] == operator_digest and
            calibration["unit"] == unit, "MEASUREMENT_CALIBRATION_BINDING")
    require(type(calibration["method"]) is str and calibration["method"],
            "MEASUREMENT_CALIBRATION_METHOD")
    require(calibration["partition"] == "calibration" and calibration["status"] == "adopted",
            "MEASUREMENT_CALIBRATION_ADOPTION")
    return {"format": calibration["format"], "source_digest": None,
            "row_key_column": None, "row_keys": []}


def _verify_public_observation(
    value: Any, *, attachments: Mapping[str, bytes] | None,
) -> dict[str, Any]:
    """Adapt public study-row bytes without supplied observations or partitions."""
    value = _fields(value, {
        "format", "id", "study", "source_digest", "source_row", "operator_digest",
        "calibration_digest", "unit", "covariance", "bias_groups",
        "measurement_uncertainty", "structural_discrepancy", "tolerance",
    }, "PUBLIC_OBSERVATION_FIELDS")
    require(value["format"] == "scicert-public-observation/0.1", "MEASUREMENT_FORMAT")
    source_digest = _digest(value["source_digest"], "MEASUREMENT_SOURCE")
    source_raw = _attachment(
        attachments, source_digest, "MEASUREMENT_SOURCE_ATTACHMENT_REQUIRED")
    source_row = _fields(value["source_row"], {
        "row_key_column", "row_key", "series_column", "regime_column", "partition_column",
        "observed_column", "model_output_column", "censoring_column", "missing_data_column",
    }, "PUBLIC_OBSERVATION_SOURCE_FIELDS")
    row, columns = _csv_row(source_raw, {
        "row_key_column": source_row["row_key_column"], "row_key": source_row["row_key"],
    })
    semantic_columns = [key for key in source_row if key.endswith("_column") and
                        key != "row_key_column"]
    require(all(type(source_row[key]) is str and source_row[key] in columns
                for key in semantic_columns), "PUBLIC_OBSERVATION_SOURCE_COLUMNS")
    require(len({source_row[key] for key in semantic_columns}) == len(semantic_columns),
            "PUBLIC_OBSERVATION_SOURCE_COLUMNS")
    for key in ("series_column", "regime_column", "partition_column",
                "censoring_column", "missing_data_column"):
        require(type(row.get(source_row[key])) is str and row[source_row[key]],
                "PUBLIC_OBSERVATION_SOURCE_CELL")
    observed_cell = _decimal(row.get(source_row["observed_column"]))
    model_cell = _decimal(row.get(source_row["model_output_column"]))
    partition = row[source_row["partition_column"]]
    require(partition in {"calibration", "validation", "replication"}, "VALIDATION_PARTITION")
    require(row[source_row["censoring_column"]] == "none", "CENSORING_SEMANTICS")
    require(row[source_row["missing_data_column"]] == "none", "MISSING_DATA_SEMANTICS")
    observed_locator = {
        "row_key_column": source_row["row_key_column"], "row_key": source_row["row_key"],
        "column": source_row["observed_column"],
    }
    model_locator = {
        "row_key_column": source_row["row_key_column"], "row_key": source_row["row_key"],
        "column": source_row["model_output_column"],
    }
    internal = {
        "format": "scicert-real-observation/0.1",
        "id": value["id"], "study": value["study"],
        "series": row[source_row["series_column"]], "regime": row[source_row["regime_column"]],
        "partition": partition, "origin": "real", "source_digest": source_digest,
        "source_locator": observed_locator, "operator_digest": value["operator_digest"],
        "calibration_digest": value["calibration_digest"],
        "model_output": format_q(Fraction(model_cell)),
        "observed_value": format_q(Fraction(observed_cell)), "unit": value["unit"],
        "covariance": value["covariance"], "bias_groups": value["bias_groups"],
        "censoring": "none", "missing_data": "none",
        "measurement_uncertainty": value["measurement_uncertainty"],
        "structural_discrepancy": value["structural_discrepancy"],
        "tolerance": value["tolerance"],
    }
    witness = verify_real_observation(internal, attachments=attachments)
    witness.update(
        source_adapter="scicert-public-observation/0.1",
        model_output_locator=model_locator,
        supplied_observed_value=False,
        supplied_model_output=False,
        supplied_partition=False,
    )
    return witness


def _verify_interval_observation(
    value: Any, *, attachments: Mapping[str, bytes] | None,
) -> dict[str, Any]:
    """Read finite observation brackets and unassessed missingness from bytes."""
    value = _fields(value, {
        "format", "id", "study", "source_digest", "source_row", "operator_digest",
        "calibration_digest", "unit", "covariance", "bias_groups",
        "measurement_uncertainty", "structural_discrepancy", "tolerance",
    }, "PUBLIC_OBSERVATION_FIELDS")
    require(value["format"] == "scicert-public-observation/0.2", "MEASUREMENT_FORMAT")
    for key in ("id", "study"):
        require(type(value[key]) is str and value[key], "MEASUREMENT_IDENTITY")
    unit = _unit(value["unit"])
    groups = value["bias_groups"]
    require(type(groups) is list and all(type(group) is str and group for group in groups) and
            len(groups) == len(set(groups)), "SHARED_BIAS")
    covariance = value["covariance"]
    require(type(covariance) is list and len(covariance) == 1 and
            type(covariance[0]) is list and len(covariance[0]) == 1 and
            rational(covariance[0][0]) > 0, "COVARIANCE_SHAPE")
    measurement_uncertainty = rational(value["measurement_uncertainty"])
    structural_discrepancy = rational(value["structural_discrepancy"])
    tolerance = rational(value["tolerance"])
    require(measurement_uncertainty >= 0 and structural_discrepancy >= 0 and tolerance >= 0,
            "MEASUREMENT_UNCERTAINTY")

    source_digest = _digest(value["source_digest"], "MEASUREMENT_SOURCE")
    operator_digest = _digest(value["operator_digest"], "MEASUREMENT_OPERATOR")
    calibration_digest = _digest(value["calibration_digest"], "MEASUREMENT_CALIBRATION")
    source_raw = _attachment(
        attachments, source_digest, "MEASUREMENT_SOURCE_ATTACHMENT_REQUIRED")
    operator_raw = _attachment(
        attachments, operator_digest, "MEASUREMENT_OPERATOR_ATTACHMENT_REQUIRED")
    calibration_raw = _attachment(
        attachments, calibration_digest, "MEASUREMENT_CALIBRATION_ATTACHMENT_REQUIRED")
    source_row = _fields(value["source_row"], {
        "row_key_column", "row_key", "series_column", "regime_column", "partition_column",
        "observed_lower_column", "observed_upper_column", "model_output_column",
        "censoring_column", "missing_data_column",
    }, "PUBLIC_OBSERVATION_SOURCE_FIELDS")
    row, columns = _csv_row(source_raw, {
        "row_key_column": source_row["row_key_column"], "row_key": source_row["row_key"],
    })
    semantic_columns = [key for key in source_row if key.endswith("_column") and
                        key != "row_key_column"]
    require(all(type(source_row[key]) is str and source_row[key] in columns
                for key in semantic_columns), "PUBLIC_OBSERVATION_SOURCE_COLUMNS")
    require(len({source_row[key] for key in semantic_columns}) == len(semantic_columns),
            "PUBLIC_OBSERVATION_SOURCE_COLUMNS")
    for key in ("series_column", "regime_column", "partition_column",
                "censoring_column", "missing_data_column"):
        require(type(row.get(source_row[key])) is str and row[source_row[key]],
                "PUBLIC_OBSERVATION_SOURCE_CELL")
    series = row[source_row["series_column"]]
    regime = row[source_row["regime_column"]]
    partition = row[source_row["partition_column"]]
    require(series and regime and partition in {"calibration", "validation", "replication"},
            "VALIDATION_PARTITION")
    censoring = row[source_row["censoring_column"]]
    missing_data = row[source_row["missing_data_column"]]
    require(censoring in {"none", "left", "right", "interval"}, "CENSORING_SEMANTICS")
    require(missing_data in {"none", "unassessed"}, "MISSING_DATA_SEMANTICS")
    lower_cell = row.get(source_row["observed_lower_column"])
    upper_cell = row.get(source_row["observed_upper_column"])
    missing = missing_data == "unassessed"
    if missing:
        require(censoring == "none" and lower_cell == "NA" and upper_cell == "NA",
                "MISSING_DATA_SEMANTICS")
        lower = upper = None
    else:
        lower = Fraction(_decimal(lower_cell))
        upper = Fraction(_decimal(upper_cell))
        require((censoring == "none" and lower == upper) or
                (censoring != "none" and lower < upper), "CENSORING_INTERVAL")
    if partition == "calibration":
        require(not missing, "CALIBRATION_MISSING_DATA")
        require(censoring == "none", "CALIBRATION_CENSORING")

    operator = _fields(decode(operator_raw), {
        "format", "study", "regime", "unit", "scale", "offset",
    }, "MEASUREMENT_OPERATOR_FIELDS")
    require(operator["format"] == "scicert-observation-operator/0.1",
            "MEASUREMENT_OPERATOR_FORMAT")
    require(operator["study"] == value["study"] and operator["regime"] == regime,
            "MEASUREMENT_OPERATOR_CONTEXT")
    require(operator["unit"] == unit, "MEASUREMENT_OPERATOR_UNIT")
    scale, offset = rational(operator["scale"]), rational(operator["offset"])
    require(scale != 0, "MEASUREMENT_OPERATOR_SCALE")
    calibration = _calibration_binding(
        calibration_raw, study=value["study"], operator_digest=operator_digest,
        unit=unit, scale=scale, offset=offset, attachments=attachments)
    model_output = Fraction(_decimal(row.get(source_row["model_output_column"])))
    prediction = scale * model_output + offset
    allowance = measurement_uncertainty + structural_discrepancy + tolerance

    if missing:
        discrepancy_lower = discrepancy_upper = None
        agreement = None
        agreement_status = "missing"
        identification_mode = "unresolved"
    else:
        discrepancy_lower = max(lower - prediction, prediction - upper, Fraction(0))
        discrepancy_upper = max(abs(lower - prediction), abs(upper - prediction))
        excess_lower = max(discrepancy_lower - allowance, Fraction(0))
        excess_upper = max(discrepancy_upper - allowance, Fraction(0))
        agreement = True if excess_upper == 0 else False if excess_lower > 0 else None
        agreement_status = ("agree" if agreement is True else
                            "disagree" if agreement is False else "indeterminate")
        identification_mode = "point" if censoring == "none" else "set-valued"
    observed_locator = {
        "row_key_column": source_row["row_key_column"], "row_key": source_row["row_key"],
        "column": source_row["observed_lower_column"],
    }
    return {
        "format": "scicert-interval-observation-witness/0.1",
        "id": value["id"], "study": value["study"], "series": series, "regime": regime,
        "partition": partition, "origin": "real", "source_digest": source_digest,
        "source_locator": observed_locator, "source_row_key": source_row["row_key"],
        "model_output_locator": {
            "row_key_column": source_row["row_key_column"], "row_key": source_row["row_key"],
            "column": source_row["model_output_column"],
        },
        "operator_digest": operator_digest, "calibration_digest": calibration_digest,
        "calibration_source_digest": calibration["source_digest"],
        "calibration_row_key_column": calibration["row_key_column"],
        "calibration_row_keys": calibration["row_keys"],
        "calibration_format": calibration["format"], "unit": unit,
        "covariance": covariance, "bias_groups": groups, "censoring": censoring,
        "missing_data": missing_data, "identification_mode": identification_mode,
        "observed_value": format_q(lower) if lower is not None and lower == upper else None,
        "observed_interval": None if missing else [format_q(lower), format_q(upper)],
        "model_output": format_q(model_output), "predicted_value": format_q(prediction),
        "absolute_discrepancy": (format_q(discrepancy_lower)
                                 if identification_mode == "point" else None),
        "absolute_discrepancy_lower": (None if missing else format_q(discrepancy_lower)),
        "absolute_discrepancy_upper": (None if missing else format_q(discrepancy_upper)),
        "measurement_uncertainty": format_q(measurement_uncertainty),
        "structural_discrepancy": format_q(structural_discrepancy),
        "tolerance": format_q(tolerance), "total_allowance": format_q(allowance),
        "empirical_agreement": agreement, "agreement_status": agreement_status,
        "source_adapter": "scicert-public-observation/0.2",
        "supplied_observed_value": False, "supplied_model_output": False,
        "supplied_partition": False, "publisher_authenticated": False,
        "physical_qualification": "NOT_ESTABLISHED",
    }


def verify_real_observation(value: Any, *, attachments: Mapping[str, bytes] | None = None) -> dict[str, Any]:
    """Verify one exact, uncensored real observation and its affine operator.

    The retained observation bytes determine the observed value. The retained
    operator bytes determine the prediction, and the retained calibration bytes
    bind that exact operator to the same study, regime-independent SI unit and
    calibration partition. Agreement is empirical evidence, not physical proof.
    Public study-row inputs additionally remove supplied values and partitions.
    """
    if type(value) is dict and value.get("format") == "scicert-public-observation/0.1":
        return _verify_public_observation(value, attachments=attachments)
    if type(value) is dict and value.get("format") == "scicert-public-observation/0.2":
        return _verify_interval_observation(value, attachments=attachments)
    value = _fields(value, {
        "format", "id", "study", "series", "regime", "partition", "origin",
        "source_digest", "source_locator", "operator_digest", "calibration_digest",
        "model_output", "observed_value", "unit", "covariance", "bias_groups",
        "censoring", "missing_data", "measurement_uncertainty",
        "structural_discrepancy", "tolerance",
    })
    require(value["format"] == "scicert-real-observation/0.1", "MEASUREMENT_FORMAT")
    for key in ("id", "study", "series", "regime"):
        require(type(value[key]) is str and bool(value[key]), "MEASUREMENT_IDENTITY")
    require(value["partition"] in {"calibration", "validation", "replication"},
            "VALIDATION_PARTITION")
    require(value["origin"] == "real", "REAL_MEASUREMENTS")
    unit = _unit(value["unit"])
    require(value["censoring"] == "none", "CENSORING_SEMANTICS")
    require(value["missing_data"] == "none", "MISSING_DATA_SEMANTICS")
    groups = value["bias_groups"]
    require(type(groups) is list and all(type(group) is str and group for group in groups) and
            len(groups) == len(set(groups)), "SHARED_BIAS")

    covariance = value["covariance"]
    require(type(covariance) is list and len(covariance) == 1 and
            type(covariance[0]) is list and len(covariance[0]) == 1 and
            rational(covariance[0][0]) > 0, "COVARIANCE_SHAPE")
    measurement_uncertainty = rational(value["measurement_uncertainty"])
    structural_discrepancy = rational(value["structural_discrepancy"])
    tolerance = rational(value["tolerance"])
    require(measurement_uncertainty >= 0 and structural_discrepancy >= 0 and tolerance >= 0,
            "MEASUREMENT_UNCERTAINTY")

    source_digest = _digest(value["source_digest"], "MEASUREMENT_SOURCE")
    operator_digest = _digest(value["operator_digest"], "MEASUREMENT_OPERATOR")
    calibration_digest = _digest(value["calibration_digest"], "MEASUREMENT_CALIBRATION")
    source_raw = _attachment(attachments, source_digest, "MEASUREMENT_SOURCE_ATTACHMENT_REQUIRED")
    operator_raw = _attachment(attachments, operator_digest, "MEASUREMENT_OPERATOR_ATTACHMENT_REQUIRED")
    calibration_raw = _attachment(
        attachments, calibration_digest, "MEASUREMENT_CALIBRATION_ATTACHMENT_REQUIRED")

    cell = _csv_cell(source_raw, value["source_locator"])
    observed = rational(value["observed_value"])
    require(observed == Fraction(cell), "MEASUREMENT_OBSERVATION_VALUE_BINDING")
    operator = _fields(decode(operator_raw), {
        "format", "study", "regime", "unit", "scale", "offset",
    }, "MEASUREMENT_OPERATOR_FIELDS")
    require(operator["format"] == "scicert-observation-operator/0.1",
            "MEASUREMENT_OPERATOR_FORMAT")
    require(operator["study"] == value["study"] and operator["regime"] == value["regime"],
            "MEASUREMENT_OPERATOR_CONTEXT")
    require(operator["unit"] == unit, "MEASUREMENT_OPERATOR_UNIT")
    scale, offset = rational(operator["scale"]), rational(operator["offset"])
    require(scale != 0, "MEASUREMENT_OPERATOR_SCALE")
    calibration = _calibration_binding(
        calibration_raw, study=value["study"], operator_digest=operator_digest,
        unit=unit, scale=scale, offset=offset, attachments=attachments)

    model_output = rational(value["model_output"])
    prediction = scale * model_output + offset
    discrepancy = abs(observed - prediction)
    allowance = measurement_uncertainty + structural_discrepancy + tolerance
    return {
        "format": "scicert-real-observation-witness/0.1",
        "id": value["id"],
        "study": value["study"],
        "series": value["series"],
        "regime": value["regime"],
        "partition": value["partition"],
        "origin": "real",
        "source_digest": source_digest,
        "source_locator": value["source_locator"],
        "source_row_key": value["source_locator"]["row_key"],
        "model_output_locator": None,
        "operator_digest": operator_digest,
        "calibration_digest": calibration_digest,
        "calibration_source_digest": calibration["source_digest"],
        "calibration_row_key_column": calibration["row_key_column"],
        "calibration_row_keys": calibration["row_keys"],
        "calibration_format": calibration["format"],
        "unit": unit,
        "covariance": covariance,
        "bias_groups": groups,
        "censoring": value["censoring"],
        "observed_value": format_q(observed),
        "model_output": format_q(model_output),
        "predicted_value": format_q(prediction),
        "absolute_discrepancy": format_q(discrepancy),
        "measurement_uncertainty": format_q(measurement_uncertainty),
        "structural_discrepancy": format_q(structural_discrepancy),
        "tolerance": format_q(tolerance),
        "total_allowance": format_q(allowance),
        "empirical_agreement": discrepancy <= allowance,
        "publisher_authenticated": False,
        "physical_qualification": "NOT_ESTABLISHED",
    }


def check_partitions(observations, *, independent_partitions=("calibration", "validation")):
    """Detect declared overlap. Undeclared physical dependence remains a premise."""
    by_data = {}
    by_group = {}
    for ref, payload in observations:
        partition = payload["partition"]
        key = payload["data"]["sha256"]
        by_data.setdefault(key, set()).add(partition)
        for group in payload["systematic_error_groups"]:
            by_group.setdefault(group, set()).add(partition)
        require(len(payload["systematic_error_groups"]) ==
                len(set(payload["systematic_error_groups"])), "DUPLICATE_SYSTEMATIC_GROUP")
    selected = set(independent_partitions)
    require(all(len(parts & selected) <= 1 for parts in by_data.values()), "PARTITION_DATA_LEAKAGE")
    require(all(len(parts & selected) <= 1 for parts in by_group.values()), "SHARED_SYSTEMATIC_ERROR")
    return {"declared_partitions_disjoint": True, "physical_independence_proved": False}
