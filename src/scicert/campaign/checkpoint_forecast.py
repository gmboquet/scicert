"""Execute both frozen predictors in the coordinates of a protected comparison."""
import csv
from io import StringIO

from ..core.errors import VerificationError, require
from ..core.measures import unit as chart_unit
from ..numerics.rational import rational
from ..policy.observed_training import _number, symbol_scale, validate_target_chart
from . import calibrated_fit, linear_fit, relu_fit, routed_forecast

RULE = "exact-linear-with-fixed-interval-offsets/v1"
RELU_RULE = "exact-dense-relu-with-fixed-interval-offsets/v1"
RULES_BY_FIT = {linear_fit.PROFILE: RULE, calibrated_fit.PROFILE: RULE, relu_fit.PROFILE: RELU_RULE}
INTERVAL_RULE = routed_forecast.RULE
ROLES = ("baseline", "candidate")


def _label(value):
    return type(value) is str and 0 < len(value) <= 128 and value.strip() == value


def validate(plan):
    execution = plan["checkpoint_execution"]
    require(type(execution) is dict, "PROMOTION_FORECAST_RULE")
    if routed_forecast.enabled(plan):
        routed_forecast.validate(plan)
    else:
        _measured_schema(plan)
    offsets = execution["interval_offsets"]
    require(type(offsets) is dict and set(offsets) == set(ROLES), "PROMOTION_FORECAST_OFFSETS")
    for bounds in offsets.values():
        require(type(bounds) is list and len(bounds) == 2 and rational(bounds[0],128) <= 0 <= rational(bounds[1],128),
                "PROMOTION_FORECAST_OFFSETS")


def _measured_schema(plan):
    execution = plan["checkpoint_execution"]
    require(set(execution) == {"rule","features","target","interval_offsets"}
            and execution["rule"] in (RULE, RELU_RULE), "PROMOTION_FORECAST_RULE")
    target = execution["target"]
    require(type(target) is dict and set(target) == {"column","target_id","unit","chart"}
            and _label(target["column"]) and target["target_id"] == plan["target"], "PROMOTION_FORECAST_TARGET")
    validate_target_chart(target)
    kind = "point" if plan["semantics"] == "absolute-temperature" else "difference"
    require(chart_unit(target["chart"])[0][0] == kind, "PROMOTION_FORECAST_TARGET")
    features = execution["features"]
    require(type(features) is list and 1 <= len(features) <= 128 and
            all(type(field) is dict and set(field) == {"column","unit"} and _label(field["column"]) for field in features),
            "PROMOTION_FORECAST_FEATURES")
    columns = [field["column"] for field in features]
    require(target["column"] not in columns and len(set(columns)) == len(columns), "PROMOTION_FORECAST_FEATURES")
    for field in features:
        symbol_scale(field["unit"])


def validate_row(plan, row):
    execution = plan["checkpoint_execution"]
    locator = row["predictor_locator"]
    require(type(locator) is dict and set(locator) == {"column","value"} and all(_label(v) for v in locator.values()),
            "PROMOTION_FORECAST_LOCATOR")
    if routed_forecast.enabled(plan):
        routed_forecast.validate_row(plan, row)
        return
    names = {f["column"] for f in execution["features"]}
    require(locator["column"] not in names and
            row["locator"]["measurement_column"] not in names | {locator["column"]} and
            execution["target"]["column"] != locator["column"], "PROMOTION_FORECAST_FEATURES")
    validate_target_chart({"unit":row["observation_unit"],"chart":row["observation_chart"]})
    require(chart_unit(row["observation_chart"])[0] == chart_unit(execution["target"]["chart"])[0],
            "PROMOTION_FORECAST_TARGET_CHART")


def selections(plan):
    """Collect unique case rows and fix one indexing column per original table."""
    tables = {}
    for row in plan["cases"]:
        locator = row["predictor_locator"]
        column, wanted = tables.setdefault(row["predictor_source"], (locator["column"], {}))
        require(column == locator["column"] and locator["value"] not in wanted, "PROMOTION_FORECAST_ROW_REUSE")
        wanted[locator["value"]] = row["case"]
    return tables


def dependencies(plan):
    sources = {row["predictor_source"] for row in plan["cases"]}
    target = plan["checkpoint_execution"]["target"]
    if routed_forecast.enabled(plan):
        return sources | {target[k] for k in ("claim", "intended_use", "frame", "time_datum")}
    origin = target["chart"]["type"].get("origin")
    if origin:
        sources.add(origin)
    return sources


def inputs(plan, files):
    """Read each fixed feature table once and recover only the declared rows."""
    routed = routed_forecast.enabled(plan)
    execution = plan["checkpoint_execution"]
    feature_columns = [field["name" if routed else "column"] for field in execution["features"]]
    cases = {row["case"]: row for row in plan["cases"]} if routed else {}
    values = {}
    for key,(column,wanted) in selections(plan).items():
        try:
            reader = csv.reader(StringIO(files[key].decode("utf-8"),newline=""),strict=True)
            header = next(reader, [])
            expected = {column, *feature_columns}
            if routed:
                expected.add(routed_forecast.SUPPORT_COLUMN)
            require(len(header) == len(expected) and set(header) == expected,
                    "PROMOTION_FORECAST_HEADER")
            id_index = header.index(column)
            indices = [header.index(name) for name in feature_columns]
            support_index = header.index(routed_forecast.SUPPORT_COLUMN) if routed else None
            seen = set()
            for cells in reader:
                require(len(cells) == len(header),"PROMOTION_FORECAST_CSV")
                name = cells[id_index]
                require(name and name not in seen,"PROMOTION_FORECAST_ROW_ID")
                seen.add(name)
                if name in wanted:
                    case = wanted[name]
                    values[case] = [_number(cells[i]) for i in indices]
                    if routed:
                        routed_forecast.verify_inputs(execution, cases[case], values[case], cells[support_index])
            require(wanted.keys() <= seen,"PROMOTION_FORECAST_MISSING")
        except (UnicodeError,csv.Error) as error:
            raise VerificationError("PROMOTION_FORECAST_CSV") from error
    return values


def forecast(plan, checkpoint, role, features):
    execution = plan["checkpoint_execution"]
    target = execution["target"]
    if routed_forecast.enabled(plan):
        center, symbol = routed_forecast.predict(execution, checkpoint, features)
    else:
        require(execution["rule"] in (RULE, RELU_RULE), "PROMOTION_FORECAST_RULE")
        predict = relu_fit.predict if execution["rule"] == RELU_RULE else linear_fit.predict
        center = rational(predict(checkpoint, features, expected_features=execution["features"], expected_target=target),3072)
        symbol = target["unit"]
    lo,hi = (rational(x,128) for x in execution["interval_offsets"][role])
    return center,symbol,(center+lo,center+hi)
