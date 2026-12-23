"""Exact extrema and time means of a registered quadratic state with affine initial conditions."""
from dataclasses import dataclass
from fractions import Fraction
import re

from ..core.errors import require
from ..core.measures import unit
from . import continuous_forward as forward
from .rational import format_q


FORMAT = "scicert-physical-history-window/1"


@dataclass(frozen=True)
class Window:
    state: str
    support: str
    time_datum: str
    interval: tuple[Fraction, Fraction]
    statistic: str
    kind: tuple
    unit: dict
    structural_error: Fraction
    operator: str
    threshold: Fraction


def read_window(doc, target_id, ref, target_kind, budget):
    """Bind a registered trajectory functional to the physical target, clock and canonical unit type."""
    forward._fields(doc, ("format", "target_id", "state", "support", "time_datum", "time_unit",
                          "window", "statistic", "unit", "structural_error", "event"), "HISTORY_WINDOW_FIELDS")
    require(doc["format"] == FORMAT and doc["target_id"] == target_id == ref["target_id"]
            and doc["time_unit"] == "s" and doc["statistic"] in ("minimum", "maximum", "mean"),
            "HISTORY_WINDOW_TARGET")
    probe = ref["probes"]["target"]
    require(type(probe) is dict and all(forward._label(doc[k]) and doc[k] == probe.get(k)
                                       for k in ("state", "support", "time_datum"))
            and re.fullmatch(r"sha256:[0-9a-f]{64}", doc["time_datum"]), "HISTORY_WINDOW_TARGET_PROBE")
    times = doc["window"]
    require(type(times) is list and len(times) == 2, "HISTORY_WINDOW_INTERVAL")
    a, b = (forward._number(t, budget) for t in times)
    require(a <= b and (doc["statistic"] != "mean" or a < b), "HISTORY_WINDOW_INTERVAL")
    kind, scale, offset = unit(doc["unit"], budget)
    require(kind == target_kind, "HISTORY_WINDOW_UNIT")
    error = budget.fraction(scale * forward._number(doc["structural_error"], budget))
    require(error >= 0, "HISTORY_WINDOW_PATH_ERROR")
    event = doc["event"]
    forward._fields(event, ("operator", "threshold"), "HISTORY_WINDOW_EVENT")
    require(event["operator"] in ("at-least", "at-most"), "HISTORY_WINDOW_EVENT")
    threshold = budget.fraction(budget.fraction(scale * forward._number(event["threshold"], budget)) + offset)
    return Window(doc["state"], doc["support"], doc["time_datum"], (a, b), doc["statistic"],
                  kind, doc["unit"], error, event["operator"], threshold)


def functional(law, bounds, window, budget):
    """Return the affine window response and the evaluated rational trajectory coefficients."""
    start, end, datum, supports, trajectories = forward._trajectories(law, bounds, budget)
    a, b = window.interval
    require(start <= a <= b <= end, "HISTORY_WINDOW_HORIZON")
    require(datum == window.time_datum and window.state in trajectories
            and supports[window.state] == window.support, "HISTORY_WINDOW_DYNAMICS_BINDING")
    kind, (initial, coefficients), rate, curvature = trajectories[window.state]
    require(kind == window.kind, "HISTORY_WINDOW_UNIT")
    x, y = budget.fraction(a - start), budget.fraction(b - start)
    candidates, at, mean = [], None, None
    if window.statistic == "mean":
        # Integrate in elapsed seconds. The divided difference avoids cancellation in a short interval.
        first = budget.fraction(budget.fraction(x + y) / 2)
        second = budget.fraction(budget.fraction(budget.fraction(x * x) + budget.fraction(x * y)
                                                 + budget.fraction(y * y)) / 3)
        mean = budget.fraction(budget.fraction(rate * first) + budget.fraction(curvature * second))
        delta = mean
    else:
        times = [a] if a == b else [a, b]
        if curvature:
            stationary = budget.fraction(start + budget.fraction(-rate / budget.fraction(2 * curvature)))
            if a < stationary < b:
                times.insert(1, stationary)
        for t in times:
            d = budget.fraction(t - start)
            value = budget.fraction(d * budget.fraction(rate + budget.fraction(curvature * d)))
            candidates.append((t, value))
        select = min if window.statistic == "minimum" else max
        at, delta = select(candidates, key=lambda entry: entry[1])
    constant = budget.fraction(initial + delta)
    response = forward.Response(kind, constant, coefficients, window.interval, forward.ZERO, window.structural_error)
    profile = {"window": [format_q(a), format_q(b)], "statistic": window.statistic,
               "origin_time": format_q(start), "nominal_trajectory_offset": format_q(delta),
               "affine_constant": format_q(constant),
               "nuisance_coefficients": {k: format_q(c) for k, c in zip(bounds, coefficients, strict=True)},
               "extremizing_time": None if at is None else format_q(at),
               "evaluated_candidates": [{"time": format_q(t), "trajectory_offset": format_q(v)} for t, v in candidates],
               "mean_trajectory_offset": None if mean is None else format_q(mean),
               "structural_error": format_q(window.structural_error)}
    return response, profile
