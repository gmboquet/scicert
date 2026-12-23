"""Bind released instrument readings to their frozen prospective forecast."""
import re

from ..core.budget import Budget, Limits
from ..core.codec import canonical, decode, raw_digest
from ..core.errors import require
from ..core.measures import unit
from ..numerics.rational import format_q, rational
from ..packages.evidence import original_bytes
from . import coupled_history, finite_world_measurements as model, measurement_context


SUPPORT = "scicert-planned-reading-support/1"
ACQUISITION = "scicert-planned-reading-acquisition/1"
RULE = "binary-brier-loss/v1"
ERROR = "PLANNED_READING_RELEASE"


def forecast_summary(fit):
    """Return the issued probabilities used to score the observed binary outcome."""
    return {"readings": fit["planned_readings"], "result_kind": fit["planned_reading_result_kind"],
            "inside_probability_by_prior": {name: row["planned_reading_probability"]
                                            for name, row in fit["posteriors"].items()},
            "inside_probability_over_priors": fit["planned_reading_probability_over_priors"],
            "score_rule": RULE}


def _pin(value):
    return type(value) is str and re.fullmatch(r"sha256:[0-9a-f]{64}", value) is not None


def _fields(row, fields, code):
    require(type(row) is dict and row.keys() == set(fields), ERROR + code)


def _prepare(raw, fit, originals, budget, *, acquisition_bytes=0):
    support = decode(raw, budget.limits)
    _fields(support, ("format", "instruments"), "_SUPPORT")
    rows = support["instruments"]
    require(support["format"] == SUPPORT and type(rows) is dict and 1 <= len(rows) <= 8, ERROR + "_SUPPORT")
    require(type(fit) is dict and fit.get("format") in coupled_history.PLANNED_FORMATS.values()
            and type(fit.get("planned_readings")) is dict, ERROR + "_FROZEN_FIT")
    forecast = fit["planned_readings"].get("readings")
    require(type(forecast) is list and len(forecast) == len(rows), ERROR + "_ROSTER")
    designs = {}
    pins = set()
    total_bytes = len(raw) + acquisition_bytes
    for item in forecast:
        require(type(item) is dict and model._name(item.get("channel")), ERROR + "_FORECAST_CHANNEL")
        name = item["channel"]
        require(name in rows and name not in designs, ERROR + "_ROSTER")
        row = rows[name]
        _fields(row, ("instrument", "sample", "family", "collection"), "_SUPPORT")
        pin = row["instrument"]
        require(pin == item.get("instrument_source") and _pin(pin) and pin not in pins and model._name(row["sample"])
                and _pin(row["family"]) and _pin(row["collection"]), ERROR + "_INSTRUMENT")
        pins.add(pin)
        source = original_bytes(originals, pin, error_code=ERROR + "_DESIGN_SOURCE", nonempty=True)
        total_bytes += len(source)
        require(total_bytes <= budget.limits.bytes, "BYTE_LIMIT", "Planned instrument originals and support")
        design = decode(source, budget.limits)
        _fields(design, ("format", "channel", "quantity", "support", "unit", "absolute_error",
                         "age", "time_unit", "time_datum"), "_DESIGN")
        require(design["format"] == measurement_context.PLANNED_CHANNEL_FORMAT and design["channel"] == name
                and canonical(design["unit"], budget.limits) == canonical(item.get("original_reading_unit"), budget.limits)
                and design["absolute_error"] == item.get("original_absolute_error"), ERROR + "_DESIGN")
        kind, scale, offset = unit(design["unit"], budget)
        bits = min(256, budget.limits.input_integer_bits)
        width = budget.fraction(rational(design["absolute_error"], bits) * scale)
        require(width > 0 and format_q(width) == item.get("triangular_half_width"), ERROR + "_DESIGN_WIDTH")
        interval_kind, interval_scale, interval_offset = unit(item.get("unit"), budget)
        require(interval_kind == kind, ERROR + "_UNIT")
        interval = tuple(budget.fraction(budget.fraction(rational(item.get(k), bits) * interval_scale) + interval_offset)
                         for k in ("lower", "upper"))
        require(interval[0] <= interval[1] and [format_q(q) for q in interval] == item.get("canonical_interval"),
                ERROR + "_FORECAST_INTERVAL")
        designs[name] = (design["unit"], scale, offset, interval)
    require(sorted(pins) == fit.get("planned_instrument_digests"), ERROR + "_ROSTER")
    return rows, designs


def support_rows(raw, fit, originals, *, budget=None):
    """Return the adopted support rows after binding each design to its original bytes."""
    budget = budget or Budget(Limits(input_integer_bits=256, arithmetic_bits=8192))
    return _prepare(raw, fit, originals, budget)[0]


def _outcome_band(band, inside, budget):
    if band is None:
        return None
    require(type(band) is list and len(band) == 2, ERROR + "_PROBABILITY")
    lo, hi = (rational(v, min(8192, budget.limits.arithmetic_bits)) for v in band)
    require(0 <= lo <= hi <= 1, ERROR + "_PROBABILITY")
    if inside:
        return lo, hi
    return budget.fraction(1-hi), budget.fraction(1-lo)


def _loss(band, observed, budget):
    error = _outcome_band(band, not observed, budget)
    if error is None:
        return None
    lo, hi = error
    return budget.fraction(lo*lo), budget.fraction(hi*hi)


def _wire(band):
    return None if band is None else [format_q(v) for v in band]


def observed_world_comparison(view, observed, *, budget=None):
    """Compare the released binary outcome's conditional likelihood under each fitted world."""
    budget = budget or Budget(Limits(input_integer_bits=256, arithmetic_bits=8192))
    require(type(observed) is bool and type(view) is dict
            and model._name(view.get("first")) and model._name(view.get("second")) and view["first"] != view["second"],
            ERROR + "_WORLD_COMPARISON")
    result, bands = {}, {}
    for role in ("first", "second"):
        field = role + "_interval_probability"
        kind = view.get(role + "_result_kind")
        require(field in view, ERROR + "_WORLD_COMPARISON")
        band = _outcome_band(view[field], observed, budget)
        if band is None:
            require(kind in ("zero-evidence", "unresolved"), ERROR + "_WORLD_COMPARISON")
        else:
            require(kind == ("exact-posterior-quantities" if band[0] == band[1] else "outer-enclosure"),
                    ERROR + "_WORLD_COMPARISON")
        bands[role] = band
        result[role] = view[role]
        result[role + "_probability"] = _wire(band)
        result[role + "_result_kind"] = kind
    first, second = bands["first"], bands["second"]
    if "zero-evidence" in (result["first_result_kind"], result["second_result_kind"]):
        status = "zero-fit-evidence"
    elif first is None or second is None:
        status = "unresolved-fit"
    elif first == second == (0, 0):
        status = "both-zero-predictive-probability"
    elif first[0] > second[1]:
        status = "first-favored"
    elif second[0] > first[1]:
        status = "second-favored"
    elif first == second and first[0] == first[1]:
        status = "equal-predictive-probability"
    else:
        status = "inconclusive"
    return {**result, "status": status}


def score(fit, support_pin, support_raw, acquisition_pin, acquisition_raw, originals, *, budget=None):
    """Score the frozen joint inside/outside probability and select its issued conditional target report."""
    budget = budget or Budget(Limits(input_integer_bits=256, arithmetic_bits=8192))
    require(type(support_raw) is bytes and type(acquisition_raw) is bytes, ERROR + "_BYTES")
    require(len(support_raw) + len(acquisition_raw) <= budget.limits.bytes, "BYTE_LIMIT")
    require(raw_digest(support_raw) == support_pin and raw_digest(acquisition_raw) == acquisition_pin, ERROR + "_DIGEST")
    rows, designs = _prepare(support_raw, fit, originals, budget, acquisition_bytes=len(acquisition_raw))
    acquisition = decode(acquisition_raw, budget.limits)
    _fields(acquisition, ("format", "support", "readings"), "_ACQUISITION")
    readings = acquisition["readings"]
    require(acquisition["format"] == ACQUISITION and acquisition["support"] == support_pin
            and type(readings) is dict and readings.keys() == rows.keys(), ERROR + "_ACQUISITION")
    events = {}
    for name, reading in readings.items():
        _fields(reading, ("instrument", "unit", "value"), "_READING")
        chart, scale, offset, interval = designs[name]
        require(reading["instrument"] == rows[name]["instrument"]
                and canonical(reading["unit"], budget.limits) == canonical(chart, budget.limits), ERROR + "_READING")
        value = rational(reading["value"], min(256, budget.limits.input_integer_bits))
        canonical_value = budget.fraction(budget.fraction(value * scale) + offset)
        events[name] = interval[0] <= canonical_value <= interval[1]
    observed = all(events.values())
    side = "inside" if observed else "outside"
    reports = fit.get("posteriors")
    require(type(reports) is dict and 1 <= len(reports) <= 64, ERROR + "_FROZEN_FIT")
    losses, selected = {}, {}
    for name, report in reports.items():
        budget.tick()
        require(type(report) is dict and "planned_reading_probability" in report
                and type(report.get("planned_outcomes")) is dict and side in report["planned_outcomes"], ERROR + "_FROZEN_FIT")
        losses[name] = _loss(report["planned_reading_probability"], observed, budget)
        view = report["planned_outcomes"][side]
        _fields(view, ("status", "evidence", "target_probability"), "_FROZEN_FIT")
        selected[name] = dict(view)
    hull = None
    if all(loss is not None for loss in losses.values()):
        hull = min(lo for lo, _ in losses.values()), max(hi for _, hi in losses.values())
    result = {"score_rule": RULE, "result_kind": fit["planned_reading_result_kind"],
              "release": acquisition_pin, "support": support_pin, "channel_events": events, "event_observed": observed,
              "brier_loss_by_prior": {name: _wire(loss) for name, loss in losses.items()}, "brier_loss_over_priors": _wire(hull),
              "conditional_target_by_prior": selected, "conditional_result_kind": fit[f"planned_{side}_result_kind"],
              "conditional_target_over_priors": fit[f"planned_target_probability_if_{side}_over_priors"]}
    if fit["format"] == coupled_history.PLANNED_COMPARISON_RESULT:
        result["observed_world_comparison"] = observed_world_comparison(fit.get("planned_world_comparison"), observed, budget=budget)
    canonical(result, budget.limits)
    return result
