"""Check original case forecasts against a source predictor before releasing split conformal bands.

Inputs are scalar differences or points with exact physical dimensions. The registered
CSV distinguishes each feature's acquisition support from the forecast case support.
Point coordinates carry their physical origin through the source type and every comparison.
"""
from collections.abc import Mapping
import csv
from io import StringIO

from scicert.core.codec import canonical, decode, raw_digest
from scicert.core.errors import VerificationError, require
from scicert.core.measures import unit
from scicert.language.v1.affine import AffinePoint, point_type
from scicert.language.v1.ast import LanguageError
from scicert.language.v1.compiler import compile_source, run_compiled_many
from scicert.language.v1.modules import MAX_MODULES, resolve
from scicert.language.v1.parser import DEFAULT_LIMITS, IDENTIFIER
from scicert.language.v1.runtime import Quantity
from scicert.language.v1.types import quantity_type
from scicert.numerics.rational import format_q, rational
from scicert.policy.observed_training import _number, validate_target_chart

from . import block_conformal as conformal

LANGUAGE_FORMAT = "scicert-language-executed-block-conformal-validation/1"
REQUEST = "scicert-executed-block-conformal-request/1"
CONFIGURATION = "scicert-block-source-predictor-configuration/1"
REPORT = "scicert-executed-block-conformal-report/1"
KEYS = (*conformal.KEYS, "model_digest", "configuration_digest", "features_digest", "target", "risk")
SUPPORT = ("case", "block", "family", "partition", "spatial_support", "temporal_support")


def _fields(obj, keys, error):
    require(type(obj) is dict and set(obj) == set(keys), error)


def _pin(key):
    require(type(key) is str and conformal.DIGEST.fullmatch(key), "EXECUTED_CONFORMAL_PIN")
    return key


def _name(key):
    return type(key) is str and IDENTIFIER.fullmatch(key) is not None


def _chart(spec):
    validate_target_chart(spec)
    return unit(spec["chart"])


def _source_type(measure):
    kind, axes, origin = measure
    return point_type(axes, origin) if kind == "point" else quantity_type(axes)


def feature_row_identity(header, cells):
    """Commit the original CSV field strings, including locator, roles, physical supports and column names."""
    return raw_digest(canonical({"format": "scicert-block-predictor-feature-row/1",
                                 "header": list(header), "cells": list(cells)}))


def _schema(config, target):
    features = config["features"]
    require(type(features) is list and features, "EXECUTED_CONFORMAL_FEATURE_SCHEMA")
    header = list(SUPPORT)
    contract = {}
    feature_ids = set()
    reserved = {key.casefold() for key in (*SUPPORT, "forecast", "measurement", target)}
    for feature in features:
        _fields(feature, ("input", "feature", "column", "unit", "chart"), "EXECUTED_CONFORMAL_FEATURE_SCHEMA")
        name, feature_id, col = (feature[k] for k in ("input", "feature", "column"))
        require(_name(name) and _name(col) and conformal._label(feature_id)
                and not reserved.intersection(s.casefold() for s in (name, feature_id, col))
                and name not in contract and feature_id not in feature_ids, "EXECUTED_CONFORMAL_FEATURE_SCHEMA")
        contract[name] = (feature_id, _chart(feature))
        feature_ids.add(feature_id)
        header.extend((col, col + "__spatial_support", col + "__temporal_support"))
    require(len(header) == len(set(header)), "EXECUTED_CONFORMAL_FEATURE_SCHEMA")
    return contract, header


def _features(raw, adopted, roster, header, contract):
    require(type(adopted) is list and len(adopted) == len(roster) <= conformal.MAX_CASES,
            "EXECUTED_CONFORMAL_CASE_CENSUS")
    seen, result = set(), {}
    try:
        rows = csv.reader(StringIO(raw.decode("utf-8"), newline=""), strict=True)
        require(next(rows, None) == header, "EXECUTED_CONFORMAL_FEATURE_HEADER")
        for row_number, cells in enumerate(rows, 1):
            require(len(cells) == len(header) and row_number <= len(adopted), "EXECUTED_CONFORMAL_FEATURE_ROW")
            case = cells[0]
            require(case in roster and case not in seen and tuple(cells[1:6]) == roster[case],
                    "EXECUTED_CONFORMAL_CASE_SUPPORT")
            selected = adopted[row_number - 1]
            _fields(selected, ("case", "data_row", "row_digest"), "EXECUTED_CONFORMAL_ROW_BINDING")
            row_digest = feature_row_identity(header, cells)
            require(selected["case"] == case and type(selected["data_row"]) is int and selected["data_row"] == row_number
                    and selected["row_digest"] == row_digest, "EXECUTED_CONFORMAL_ROW_BINDING")
            seen.add(case)
            inputs, supports = {}, {}
            for index, (name, (feature_id, (measure, scale, offset))) in enumerate(contract.items()):
                cell, space, time = cells[6 + 3*index:9 + 3*index]
                require(conformal._label(space) and conformal._label(time), "EXECUTED_CONFORMAL_FEATURE_SUPPORT")
                reference = rational(_number(cell)) * scale + offset
                kind, axes, origin = measure
                inputs[name] = (AffinePoint(reference, axes, origin) if kind == "point" else Quantity(reference, axes))
                supports[name] = {"feature": feature_id, "spatial_support": space, "temporal_support": time,
                                  "reference_value": format_q(reference)}
            result[case] = (inputs, {"case": case, "data_row": row_number, "row_digest": row_digest,
                                     "feature_inputs": supports})
    except (UnicodeError, csv.Error) as error:
        raise VerificationError("EXECUTED_CONFORMAL_FEATURE_ROW") from error
    require(seen == roster.keys(), "EXECUTED_CONFORMAL_CASE_CENSUS")
    return result


def _program(source, imports, binding, contract, output_measure):
    require(_name(binding), "EXECUTED_CONFORMAL_PROGRAM")
    linked = resolve(source, imports)
    require(all(d.kind not in ("foreign", "scientific") and tuple(d.get("effects", ("pure",))) == ("pure",)
                for d in linked.module.declarations), "EXECUTED_CONFORMAL_PURE_MODEL")
    artifact = compile_source(source, imports)
    inputs = {name: _source_type(chart[0]).export() for name, (_, chart) in contract.items()}
    require(artifact["inputs"] == inputs, "EXECUTED_CONFORMAL_INPUT_TYPES")
    require(artifact["bindings"].get(binding) == _source_type(output_measure).export(),
            "EXECUTED_CONFORMAL_OUTPUT_TYPE")
    return artifact


def evaluate(value, attachments, request):
    """Run the adopted source on exact registered covariates for every calibration and validation case."""
    require(isinstance(value, Mapping) and set(value)-{"format"} == set(KEYS)
            and value.get("format", LANGUAGE_FORMAT) == LANGUAGE_FORMAT and isinstance(attachments, Mapping)
            and len(attachments) <= 4096 and type(request) is bytes, "EXECUTED_CONFORMAL_INPUT")
    req = decode(request, conformal.LIMITS)
    _fields(req, ("format", "calibration_request", *KEYS), "EXECUTED_CONFORMAL_REQUEST")
    require(req["format"] == REQUEST and all(req[k] == value[k] for k in KEYS), "EXECUTED_CONFORMAL_REQUEST_BINDING")
    for key in ("calibration_request", *conformal.KEYS, "model_digest", "configuration_digest", "features_digest"):
        _pin(req[key])
    files = dict(attachments)

    def original(key, limit=conformal.LIMITS.bytes):
        raw = files.get(_pin(key))
        require(type(raw) is bytes and 0 < len(raw) <= limit and raw_digest(raw) == key, "EXECUTED_CONFORMAL_ORIGINAL")
        return raw

    # Preserve the original, independently selected split-conformal question. Its verifier
    # checks every forecast, observation, model/configuration and acquisition role against these bytes.
    base = {k: req[k] for k in (*conformal.KEYS, "target", "risk")}
    base_request = original(req["calibration_request"])
    ordinary = conformal.evaluate(base, files, base_request)["block_conformal"]
    protocol, forecasts, measurements = (decode(original(req[k]), conformal.LIMITS) for k in conformal.KEYS)
    require(protocol["model"] == req["model_digest"] and protocol["configuration"] == req["configuration_digest"],
            "EXECUTED_CONFORMAL_MODEL_BINDING")
    roster, families = conformal._roster(protocol)
    # An execution configuration also retains an exact row pin per case. Use the
    # ordinary original-file budget and the core decoder for this larger roster.
    config = decode(original(req["configuration_digest"], 4_000_000))
    _fields(config, ("format", "model", "target", "imports", "binding", "features_digest", "features", "output", "rows"),
            "EXECUTED_CONFORMAL_CONFIGURATION")
    require(config["format"] == CONFIGURATION and config["model"] == protocol["model"] and config["target"] == req["target"]
            and config["features_digest"] == req["features_digest"], "EXECUTED_CONFORMAL_CONFIGURATION")
    pins = config["imports"]
    require(type(pins) is list and 1 + len(pins) <= MAX_MODULES, "EXECUTED_CONFORMAL_IMPORTS")
    for pin in pins:
        _pin(pin)
    roles = [*pins, req["features_digest"], req["calibration_request"], *(req[k] for k in conformal.KEYS),
             protocol["model"], protocol["configuration"], forecasts["table"], measurements["table"]]
    excluded = families | {pin for row in protocol["fit_inputs"] for pin in row.values()}
    require(len(set(roles)) == len(roles) and set(roles).isdisjoint(excluded), "EXECUTED_CONFORMAL_ROLE_REUSE")
    _fields(config["output"], ("unit", "chart"), "EXECUTED_CONFORMAL_OUTPUT_CHART")
    output_measure, output_scale, output_offset = _chart(config["output"])
    forecast_measure, forecast_scale, forecast_offset = _chart(forecasts)
    require(output_measure == forecast_measure, "EXECUTED_CONFORMAL_OUTPUT_CHART")
    contract, header = _schema(config, req["target"])
    features = _features(original(req["features_digest"], 4_000_000), config["rows"], roster, header, contract)
    predicted = conformal._table(original(forecasts["table"], 4_000_000), roster, forecast=True)
    source = original(protocol["model"], DEFAULT_LIMITS.max_source_bytes)
    imports = tuple(original(pin, DEFAULT_LIMITS.max_source_bytes) for pin in pins)
    runs = []
    try:
        artifact = _program(source, imports, config["binding"], contract, output_measure)
        inputs = (features[case][0] for case in roster)
        receipts = run_compiled_many(source, artifact, inputs, dependencies=imports, binding=config["binding"])
        for (case, (block, family, partition, space, time)), receipt in zip(roster.items(), receipts, strict=True):
            _, row = features[case]
            if receipt["outcome"] != "SUCCESS":
                raise VerificationError("EXECUTED_CONFORMAL_EXECUTION", f"{case}: {receipt['diagnostic']['code']}")
            output = receipt["value"]
            kind, axes, origin = output_measure
            require(output["kind"] == ("affine_point" if kind == "point" else "quantity")
                    and output.get("dimension") == list(axes) and output.get("origin") == origin,
                    "EXECUTED_CONFORMAL_OUTPUT_TYPE")
            reference = predicted[case] * forecast_scale + forecast_offset
            require(output["value"] == format_q(reference),
                    "EXECUTED_CONFORMAL_FORECAST_MISMATCH", case)
            runs.append({**row, "block": block, "family": family, "partition": partition, "spatial_support": space,
                         "temporal_support": time, "forecast_reference_value": output["value"],
                         "model_output_in_configured_unit": format_q((reference - output_offset) / output_scale),
                         "retained_forecast_in_forecast_unit": format_q(predicted[case]),
                         "execution_receipt": receipt["identity"]})
    except LanguageError as error:
        raise VerificationError("EXECUTED_CONFORMAL_SOURCE", error.code) from error
    return {"format": REPORT, "request_digest": raw_digest(request), "calibration_request": req["calibration_request"],
            "model": protocol["model"], "imports": pins, "configuration": protocol["configuration"],
            "features_digest": req["features_digest"], "feature_schema": config["features"], "output": config["output"],
            "forecast_unit": forecasts["unit"], "binding": config["binding"], "compiled_identity": artifact["identity"],
            "module_lock_digest": artifact["execution_plan"]["module_lock_sha256"], "executions": runs,
            "source_execution_verified_for_registered_cases": True, "coordinate_kind": output_measure[0],
            "feature_availability_before_forecast_established": False, "feature_acquisition_independently_authenticated": False,
            "unreported_outcome_exposure_excluded": False, "verified_compilation": False, "block_conformal": ordinary}
