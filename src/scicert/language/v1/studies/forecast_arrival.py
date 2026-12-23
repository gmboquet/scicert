"""Bind issued model paths to a source-defined hourly mean arrival operation."""
from fractions import Fraction

from ..runtime import EnumValue, RecordValue
from .forecast_bounds import discharge_enclosure
from .forecast_data import _need
from .forecast_regional import _invoke, _physical

HOUR = 3600
HORIZON_HOURS = 6


def _discharge_band(lower, upper):
    _need(0 <= lower <= upper, "A model discharge band must be nonnegative and ordered")
    return RecordValue("DischargeBand", {"lower": _physical(lower, "m^3/s"), "upper": _physical(upper, "m^3/s")})


def _modeled_intervals(path):
    names = ("hourly_m3_s", "numerical_radius_m3_s", "input_radius_m3_s")
    columns = tuple(path.get(key, ()) for key in names)
    if any(len(values) != HORIZON_HOURS for values in columns):
        return None
    result = []
    for center, numerical, input_radius in zip(*columns, strict=True):
        center, numerical, input_radius = (Fraction(value) for value in (center, numerical, input_radius))
        _need(min(center, numerical, input_radius) >= 0, "Model arrival requires bounded nonnegative issue paths")
        result.append(discharge_enclosure(center, numerical + input_radius))
    return result


def _trajectory(path):
    budget = path["error_budget"]
    rows = budget["hourly"]
    _need(len(rows) == HORIZON_HOURS and all(
        cell["support_s"] == [i * HOUR, (i + 1) * HOUR] for i, cell in enumerate(rows)
    ), "Model arrival requires the exact six hourly mean supports")
    if budget["unbounded_terms"]:
        intervals = _modeled_intervals(path)
    else:
        intervals = [cell["interval_m3_s"] for cell in rows]
    if intervals is None or any(interval is None for interval in intervals):
        return None
    center = Fraction(budget["opening_m3_s"])
    radius = Fraction(budget["opening_radius_within_scope_m3_s"])
    _need(center >= 0 and radius >= 0, "Model opening requires nonnegative flow and uncertainty")
    opening = _discharge_band(*discharge_enclosure(center, radius))
    hours = tuple(_discharge_band(*map(Fraction, interval)) for interval in intervals)
    return RecordValue("MeanTrajectory", {"weight": _physical(Fraction(path["weight"]), "1"),
                                          "opening": opening, "hours": hours})


def evaluate(static, operation, window, paths, *, expected_weight):
    """Run a pure arrival operation only on complete bounded issue paths."""
    from .forecast_campaign import _item

    paths = tuple(paths)
    unbounded = sorted({term for path in paths for term in path["error_budget"]["unbounded_terms"]})
    members = tuple(_trajectory(path) for path in paths)
    if not members or any(member is None for member in members):
        return {"status": "OPEN_MODEL_ARRIVAL_BANDS",
                "unbounded_terms": unbounded}
    result = _invoke(static, operation, target=window, members=members)
    _need(type(result) is EnumValue and result.enum_name == "MeanArrivalDistribution" and result.case == "Assessed",
          "The native arrival operation did not assess the complete issued ensemble")
    summary, = result.values
    _need(type(summary) is RecordValue and summary.name == "MeanArrivalSummary",
          "The native arrival operation did not return its declared support")
    weight = summary.fields["new_high_weight"].fields
    _need(tuple(weight[k] for k in ("lower", "upper")) == tuple(_physical(value, "1") for value in expected_weight),
          "Native arrival weights disagree with the issued crossing envelope")
    return {"status": ("CONDITIONAL_FIRST_HIGH_HOURLY_MEAN_WITH_OPEN_PHYSICAL_TERMS" if unbounded
                       else "CONDITIONAL_FIRST_HIGH_HOURLY_MEAN"),
            "summary": _item(summary), "unbounded_terms": unbounded,
            "independent_gauge_point_support": "OPEN",
            "scope": "issued_opening_and_six_hourly_model_means_on_each_complete_path"}
