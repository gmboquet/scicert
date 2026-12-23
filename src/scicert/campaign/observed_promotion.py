"""Prospectively bound absolute-error utility on scalar held-out measurements.

The host and independent custodian commit the original measurement identities.
Each field case has one target, a fixed physical support, a row locator and two
checkpoint-specific forecasts sealed before managed access. Actual model
execution, instrument calibration, and population representativeness are
outside the scope of a successful replay.
"""
import csv
from fractions import Fraction
from io import StringIO
import re

from ..core.budget import Limits
from ..core.codec import decode, raw_digest
from ..core.errors import VerificationError, require
from ..numerics.rational import format_q, rational
from ..policy.observed_training import _number
from .scientific_training_protocol import _unit
from . import calibrated_promotion, calibration_epochs, checkpoint_forecast, routed_forecast, scientific_transfer

FORMAT = "scicert-protected-observed-absolute-error/1"
FORECAST = "scicert-protected-scalar-prediction/1"
INTERVAL_FORECAST = "scicert-protected-scalar-prediction/2"
INTERVAL_RULE = "central-prediction-interval-score/v1"
_DIGEST = re.compile(r"sha256:[a-f0-9]{64}\Z")
_LIMITS = Limits(bytes=32768, nodes=1024, string_chars=512, depth=12)
_ROLES = ("baseline", "candidate")


def _fields(obj, keys, code):
    require(type(obj) is dict and set(obj) == set(keys), code)


def _digest(d):
    require(type(d) is str and _DIGEST.fullmatch(d), "PROMOTION_OBSERVED_DIGEST")


def _chart(symbol, semantics):
    """Return exact multiplicative scale and optional temperature point origin in SI."""
    require(type(symbol) is str and len(symbol) <= 64, "PROMOTION_OBSERVED_UNIT")
    if semantics == "absolute-temperature":
        offsets = {"K": Fraction(0), "degC": Fraction(5463,20), "degF": Fraction(45967,180)}
        require(symbol in offsets, "PROMOTION_OBSERVED_UNIT")
        dimension, factor = _unit(symbol)
        return dimension, factor, offsets[symbol]
    require(semantics == "linear-difference" and symbol not in ("degC", "degF"), "PROMOTION_OBSERVED_UNIT")
    dimension, scale = _unit(symbol, difference=True)
    return dimension, scale, Fraction(0)


def _q(v):
    return rational(v, 128)


def validate_plan(p, *, intervals=False, executed=False):
    require("confirmation" in p, "PROMOTION_OBSERVED_PROTECTED_REQUIRED")
    _validate_scoring(p["observed_scoring"], p["cases"], p["confirmation"]["cases"], {p["baseline"],p["candidate"]},
                      ("baseline_prediction","candidate_prediction"), intervals=intervals, executed=executed)


def validate_prospective_scoring(plan, roster, baseline):
    """Check the original scoring rule and sources before either forecast is produced."""
    cases = [item["case_id"] for item in roster]
    holds = [{"case":item["case_id"],"source":item["source"]} for item in roster]
    _validate_scoring(plan, cases, holds, {baseline}, (), intervals=True, executed=True)


def _validate_scoring(plan, cases, holds, checkpoints, predictions, *, intervals, executed):
    require(type(plan) is dict,"PROMOTION_OBSERVED_PLAN")
    keys = {"format", "target", "semantics", "error_unit", "error_scale",
            "minimum_weighted_mae_gain", "maximum_case_error_increase", "cases"}
    if intervals:
        keys.add("interval_scoring")
    if executed:
        keys.add("checkpoint_execution")
    calibrated = "measurement_calibration" in plan
    if calibrated:
        require(intervals, "PROMOTION_CALIBRATION_INTERVAL_RULE_REQUIRED")
        keys.add("measurement_calibration")
    _fields(plan, keys, "PROMOTION_OBSERVED_PLAN")
    require(plan["format"] == FORMAT and type(plan["target"]) is str and 0 < len(plan["target"]) <= 128 and
            plan["semantics"] in ("linear-difference", "absolute-temperature") and
            _q(plan["error_scale"]) > 0 and _q(plan["minimum_weighted_mae_gain"]) >= 0 and
            _q(plan["maximum_case_error_increase"]) >= 0, "PROMOTION_OBSERVED_PLAN")
    require(type(plan["error_unit"]) is str and 0 < len(plan["error_unit"]) <= 64, "PROMOTION_OBSERVED_UNIT")
    dimension, _ = _unit(plan["error_unit"], difference=True)
    if executed:
        checkpoint_forecast.validate(plan)
    if intervals:
        rule = plan["interval_scoring"]
        # One proper score is defined for the two central quantiles at the
        # adopted level. The signable normalized loss divides that physical
        # score by this one fixed positive scale on both arms and all cases.
        _fields(rule, ("rule", "coverage", "scale", "maximum_weighted_score_increase"), "PROMOTION_INTERVAL_RULE")
        require(rule["rule"] == INTERVAL_RULE and 0 < _q(rule["coverage"]) < 1 and _q(rule["scale"]) > 0,
                "PROMOTION_INTERVAL_RULE")
        _q(rule["maximum_weighted_score_increase"])  # Signed: negative requires improvement in physical units.
    if plan["semantics"] == "absolute-temperature":
        require(plan["error_unit"] == "K", "PROMOTION_OBSERVED_UNIT")
    require(type(plan["cases"]) is list and len(plan["cases"]) == len(holds) == len(cases) <= 256, "PROMOTION_OBSERVED_ROSTER")
    originals = set()
    weight = Fraction(0)
    for case, row, hold in zip(cases, plan["cases"], holds, strict=True):
        fields = {"case", "observation", "family", "support", "locator", "observation_unit", "weight", *predictions}
        if calibrated:
            fields.add(calibrated_promotion.COLUMN)
        if executed:
            fields.update(("predictor_source", "predictor_locator", "observation_chart"))
            if routed_forecast.enabled(plan):
                fields.update(("routed_window", "routed_site"))
        _fields(row, fields, "PROMOTION_OBSERVED_CASE")
        require(row["case"] == hold["case"] == case and row["observation"] == hold["source"], "PROMOTION_OBSERVED_CASE")
        loc = row["locator"]
        _fields(loc, ("column", "value", "measurement_column"), "PROMOTION_OBSERVED_LOCATOR")
        require(all(type(v) is str and 0 < len(v) <= 128 and v == v.strip() for v in loc.values()) and
                loc["column"] != loc["measurement_column"], "PROMOTION_OBSERVED_LOCATOR")
        require(_chart(row["observation_unit"], plan["semantics"])[0] == dimension, "PROMOTION_OBSERVED_UNIT")
        if executed:
            _digest(row["predictor_source"])
            checkpoint_forecast.validate_row(plan, row)
        for k in ("observation", "family", "support", *predictions):
            _digest(row[k])
        # Protected case families and observations are already independently
        # unique. A forecast file cannot be rebound to a different arm or row.
        for k in ("observation", *predictions):
            require(row[k] not in originals, "PROMOTION_OBSERVED_ORIGINAL_REUSE")
            originals.add(row[k])
        w = _q(row["weight"])
        require(w > 0, "PROMOTION_OBSERVED_WEIGHTS")
        weight += w
        require(weight.denominator.bit_length() <= 2048, "PROMOTION_ARITHMETIC_LIMIT")
    require(weight == 1, "PROMOTION_OBSERVED_WEIGHTS")
    if executed:
        sources = set(checkpoint_forecast.selections(plan))
        require(sources.isdisjoint(originals | checkpoints), "PROMOTION_FORECAST_ORIGINAL_REUSE")
        originals.update(sources)
    if calibrated:
        calibrated_promotion.validate(plan,plan["cases"],originals | checkpoints,_chart,dimension)


def dependencies(p):
    plan = p["observed_scoring"]
    roots = {row[k] for row in plan["cases"]
             for k in ("observation", "family", "support", "baseline_prediction", "candidate_prediction")}
    if "checkpoint_execution" in plan:
        roots.update(checkpoint_forecast.dependencies(plan), (p["baseline"],p["candidate"]))
    if "measurement_calibration" in plan:
        roots.update(calibrated_promotion.pins(plan))
    return roots


def _measurement(raw, locator, *, support=None, instrument=None, timed=False, levels=None):
    try:
        table = csv.reader(StringIO(raw.decode("utf-8"), newline=""), strict=True)
        header = next(table, [])
        require(0 < len(header) <= 128 and all(header) and len(set(header)) == len(header) and
                locator["column"] in header and locator["measurement_column"] in header, "PROMOTION_OBSERVED_HEADER")
        levels = levels or {}
        require(levels.keys() <= set(header), "TRANSFER_METADATA_COLUMNS")
        context = [(header.index(axis), value) for axis, value in levels.items()]
        if support is not None:
            columns = {locator["column"], locator["measurement_column"], routed_forecast.SUPPORT_COLUMN, *levels}
            if instrument is not None:
                columns.add(calibrated_promotion.COLUMN)
            if timed:
                columns.add(calibration_epochs.TIME)
            require(set(header) == columns,
                    "ROUTED_FORECAST_MEASUREMENT_COLUMNS")
            support_index = header.index(routed_forecast.SUPPORT_COLUMN)
        if instrument is not None:
            require(calibrated_promotion.COLUMN in header, "PROMOTION_CALIBRATION_INSTRUMENT")
            instrument_index = header.index(calibrated_promotion.COLUMN)
        if timed:
            require(calibration_epochs.TIME in header, "CALIBRATION_ACQUISITION_TIME")
            time_index = header.index(calibration_epochs.TIME)
        id_column = header.index(locator["column"])
        value_column = header.index(locator["measurement_column"])
        seen, selected = set(), None
        for cells in table:
            require(len(cells) == len(header), "PROMOTION_OBSERVED_CSV")
            key = cells[id_column]
            require(key and key not in seen, "PROMOTION_OBSERVED_ROW_ID")
            seen.add(key)
            if key == locator["value"]:
                require(all(cells[index] == expected for index, expected in context), "TRANSFER_MEASUREMENT_CELL")
                if instrument is not None:
                    require(cells[instrument_index] == instrument, "PROMOTION_CALIBRATION_INSTRUMENT")
                if support is not None:
                    require(cells[support_index] == support, "ROUTED_FORECAST_SUPPORT")
                selected = _q(_number(cells[value_column])), calibration_epochs.timestamp(cells[time_index]) if timed else None
    except (UnicodeError, csv.Error) as error:
        raise VerificationError("PROMOTION_OBSERVED_CSV") from error
    require(selected is not None, "PROMOTION_OBSERVED_MISSING")
    return selected


def _prediction(raw, p, row, role):
    pred = decode(raw, _LIMITS)
    rule = p["observed_scoring"].get("interval_scoring")
    keys = {"format", "checkpoint", "case", "target", "support", "suite_digest", "harness_digest",
            "inference_budget", "tool_budget", "unit", "value"}
    _fields(pred, keys | ({"central_interval"} if rule else set()), "PROMOTION_OBSERVED_PREDICTION")
    require(pred["format"] == (INTERVAL_FORECAST if rule else FORECAST) and pred["checkpoint"] == p[role] and pred["case"] == row["case"] and
            pred["target"] == p["observed_scoring"]["target"] and pred["support"] == row["support"] and
            all(pred[k] == p[k] for k in ("suite_digest", "harness_digest")) and
            all(type(pred[k]) is int and pred[k] == p[k] for k in ("inference_budget", "tool_budget")),
            "PROMOTION_OBSERVED_PREDICTION")
    interval = None
    if rule:
        bounds = pred["central_interval"]
        _fields(bounds, ("coverage", "lower", "upper"), "PROMOTION_INTERVAL_FORECAST")
        lo, hi = _q(bounds["lower"]), _q(bounds["upper"])
        require(bounds["coverage"] == rule["coverage"] and lo <= hi, "PROMOTION_INTERVAL_FORECAST")
        interval = lo, hi
    return _q(pred["value"]), pred["unit"], interval


def _interval_outcome(lo, hi, truth, error_unit_scale, rule):
    """Gneiting–Raftery central interval score, in the physical unit of the criterion."""
    width = (hi-lo)/error_unit_scale
    distance = max(lo-truth, truth-hi, Fraction(0))/error_unit_scale
    alpha = 1-_q(rule["coverage"])
    score = width + 2*distance/alpha
    normalized = score/_q(rule["scale"])
    for value in (width, score, normalized):
        require(max(abs(value.numerator).bit_length(), value.denominator.bit_length()) <= 2048,
                "PROMOTION_ARITHMETIC_LIMIT")
    return {"width":format_q(width), "score":format_q(score), "normalized_score":format_q(normalized),
            "observation_position":"below" if truth < lo else "above" if truth > hi else "covered"}


def _interval_summary(cases, rule, error_unit):
    n = len(cases)
    alpha = 1 - _q(rule["coverage"])
    summary = {"rule":INTERVAL_RULE, "nominal_coverage":rule["coverage"],
               "lower_quantile_level":format_q(alpha/2), "upper_quantile_level":format_q(1-alpha/2), "error_unit":error_unit,
               "scale":rule["scale"], "case_count":n, "population_calibration_established":False}
    for role in _ROLES:
        sums = {k: Fraction(0) for k in ("width", "score", "weighted_width", "weighted_score", "weighted_coverage")}
        counts = {"covered":0, "below":0, "above":0}
        for case in cases:
            item = case[role+"_interval"]
            weight = rational(case["weight"])
            position = item["observation_position"]
            counts[position] += 1
            if position == "covered":
                sums["weighted_coverage"] += weight
            for key in ("width", "score"):
                value = rational(item[key], 2048)
                sums[key] += value
                sums["weighted_"+key] += weight*value
            require(all(max(abs(v.numerator).bit_length(), v.denominator.bit_length()) <= 2048 for v in sums.values()),
                    "PROMOTION_ARITHMETIC_LIMIT")
        summary[role] = {"counts":counts, "empirical_coverage":format_q(Fraction(counts["covered"], n)),
                         "weighted_empirical_coverage":format_q(sums["weighted_coverage"]),
                         "mean_width":format_q(sums["width"]/n), "weighted_mean_width":format_q(sums["weighted_width"]),
                         "mean_score":format_q(sums["score"]/n), "weighted_mean_score":format_q(sums["weighted_score"])}
    summary["weighted_score_increase"] = format_q(
        rational(summary["candidate"]["weighted_mean_score"])-rational(summary["baseline"]["weighted_mean_score"]))
    return summary


def score_originals(p, files):
    """Read digest-indexed original bytes. Return raw physical and normalized utility comparisons."""
    plan = p["observed_scoring"]
    keys = {row[k] for row in plan["cases"] for k in ("observation", "baseline_prediction", "candidate_prediction")}
    calibrated = "measurement_calibration" in plan
    if calibrated:
        keys.update(calibrated_promotion.pins(plan))
    executed = "checkpoint_execution" in plan
    if executed:
        keys.update(p[role] for role in _ROLES)
        keys.update(row["predictor_source"] for row in plan["cases"])
    require(type(files) is dict and set(files) == keys and
            all(type(v) is bytes and 0 < len(v) <= 524288 for v in files.values()) and
            sum(len(v) for v in files.values()) <= 3_000_000, "PROMOTION_OBSERVED_ORIGINALS")
    require(all(raw_digest(v) == k for k,v in files.items()), "PROMOTION_OBSERVED_ORIGINAL_BINDING")
    predictors = checkpoint_forecast.inputs(plan,files) if executed else {}
    dimension, error_scale = _unit(plan["error_unit"], difference=True)
    scale = _q(plan["error_scale"])
    maes = {role: Fraction(0) for role in _ROLES}
    cases, worst = [], Fraction(0)
    transfer_cells = scientific_transfer.case_cells(p["transfer_design"]) if "transfer_design" in p else {}
    for row in plan["cases"]:
        def reference(value, symbol):
            dim, factor, origin = _chart(symbol, plan["semantics"])
            require(dim == dimension and factor > 0, "PROMOTION_OBSERVED_UNIT")
            return value*factor + origin
        measured, when = _measurement(files[row["observation"]], row["locator"],
                                levels=transfer_cells[row["case"]][1]["levels"] if transfer_cells else None,
                                support=row["support"] if routed_forecast.enabled(plan) else None,
                                instrument=row.get(calibrated_promotion.COLUMN),
                                timed=plan.get("measurement_calibration",{}).get("rule") == calibration_epochs.RULE)
        truth = reference(measured, row["observation_unit"])
        item = {"case": row["case"], "weight": row["weight"], "measurement": format_q(measured),
                "measurement_unit": row["observation_unit"], "observation": row["observation"], "support": row["support"]}
        if when is not None:
            item[calibration_epochs.TIME] = when
        if executed:
            item.update(predictor_source=row["predictor_source"], predictor_locator=row["predictor_locator"],
                        input_values=predictors[row["case"]])
        errors = {}
        for role in _ROLES:
            value, unit, interval = _prediction(files[row[role+"_prediction"]], p, row, role)
            if executed:
                actual = checkpoint_forecast.forecast(plan, files[p[role]], role, predictors[row["case"]])
                require((value, unit, interval) == actual, "PROMOTION_EXECUTED_FORECAST_MISMATCH")
            error = abs(truth - reference(value, unit)) / error_scale
            require(max(abs(error.numerator).bit_length(), error.denominator.bit_length()) <= 2048,
                    "PROMOTION_ARITHMETIC_LIMIT")
            errors[role] = error
            # Utility is bounded for all finite errors; the separate physical
            # gates retain full losses, including changes beyond saturation.
            utility = max(Fraction(0), 1-error/scale)
            item.update({role+"_prediction":row[role+"_prediction"], role+"_value":format_q(value), role+"_unit":unit,
                         role+"_absolute_error":format_q(error), role+"_utility":format_q(utility)})
            if interval is not None:
                lo, hi = interval
                outcome = _interval_outcome(reference(lo, unit), reference(hi, unit), truth, error_scale, plan["interval_scoring"])
                item[role+"_interval"] = {"lower":format_q(lo), "upper":format_q(hi), "unit":unit, **outcome}
            maes[role] += rational(row["weight"])*error
            require(maes[role].denominator.bit_length() <= 2048, "PROMOTION_ARITHMETIC_LIMIT")
        gain = errors["baseline"] - errors["candidate"]
        item["absolute_error_gain"] = format_q(gain)
        worst = max(worst, -gain)
        cases.append(item)
    gain = maes["baseline"] - maes["candidate"]
    proper = "interval_scoring" in plan
    return {"format":FORMAT, "target":plan["target"], "error_unit":plan["error_unit"], "cases":cases,
            "weighted_baseline_mae":format_q(maes["baseline"]), "weighted_candidate_mae":format_q(maes["candidate"]),
            "weighted_mae_gain":format_q(gain), "worst_case_error_increase":format_q(worst),
            "measurement_accuracy_established":False, "checkpoint_inference_independently_executed":executed,
            **({"inference_rule":plan["checkpoint_execution"]["rule"]} if executed else {}),
            **({"forecast_interval_origin":"predeclared-fixed-offsets", "simulation_error_bounds_established":False,
                "independent_acquisition_established":False} if routed_forecast.enabled(plan) else {}),
            "uncertainty_scores_recomputed":proper, "population_generalization_established":False,
            **({"interval_skill":_interval_summary(cases, plan["interval_scoring"], plan["error_unit"])} if proper else {}),
            **({"calibrated_comparison":calibrated_promotion.assess(p,files,cases)} if calibrated else {})}
