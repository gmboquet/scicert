"""Grid observations and first sampled attainment from already admitted model paths.

There is no archive lookup or assessment here. Physical means and predicted
instrument responses are different observables, even on identical support.
"""
from fractions import Fraction as Q

from scicert.campaign.scientific_provenance import ClockWindow
from scicert.core.errors import VerificationError
from scicert.numerics.uncertainty_worlds import project_first_samples

from . import measurement_operator
from .ast import LanguageError, Span
from .exact_wire import format_rational as wire
from .graph_arithmetic import Box, MAX_BITS
from .measurement_clock import FORMAT
from .studies.archive_support import Sample, Trace, Window


def _need(row, condition, code, message):
    if not condition:
        error = LanguageError("GRAPH_" + code, message, Span(**row["span"]))
        if "source_sha256" in row:
            error.source_sha256 = row["source_sha256"]
        raise error


def _step(row, step):
    _need(row, type(step) in (Q, int) and step > 0, "SUPPORT", "Use a positive exact grid interval.")
    return Q(step)


def _sample(row, samples, index, charge):
    charge(row)
    value = samples[index]
    _need(row, isinstance(value, Box), "SUPPORT", "Supply a complete grid of bounded sample values.")
    return value


def _grid(row, samples, step, scheme):
    _need(row, scheme in ("euler", "backward_euler"), "SCHEME", "Choose a supported Euler update.")
    _need(row, len(samples) >= 2, "SUPPORT", "Include the opening state and each subsequent endpoint.")
    return _step(row, step)


def _window(row, mode, samples, first, stop, step, scheme, charge):
    if mode == "instant":
        return _sample(row, samples, stop, charge)
    if mode in ("mean", "integral"):
        # The affine selector's averaging estimate specifies left rectangles.
        # A flux integral instead uses the same endpoint as the balance update.
        right = int(mode == "integral" and scheme == "backward_euler")
        total = Box.point(Q())
        for index in range(first + right, stop + right):
            total = total + _sample(row, samples, index, charge)
        charge(row)
        return total / Q(stop - first) if mode == "mean" else total * step
    _need(row, mode in ("minimum", "maximum", "max_abs"), "SUMMARY",
          "Choose a mean, integral, point or supported extremum.")
    combine = min if mode == "minimum" else max
    # A boundary state belongs to both adjacent extremum checks.
    for index in range(first, stop + 1):
        sample = _sample(row, samples, index, charge)
        a, b = sample.lo, sample.hi
        if mode == "max_abs":
            a, b = (Q() if a <= 0 <= b else min(abs(a), abs(b))), sample.mag
        lo, hi = (a, b) if index == first else (combine(lo, a), combine(hi, b))
    return Box(lo, hi)


def summarize(row, samples, step, scheme, charge):
    """Cover the grid exactly, without dropping or padding a partial final window."""
    step = _grid(row, samples, step, scheme)
    window, mode = (row["fields"][k] for k in ("window", "mode"))
    count = len(samples) - 1
    width = Q(count) if window == "horizon" else Q(window) / step
    _need(row, width.denominator == 1 and width > 0 and count % width.numerator == 0,
          "SUPPORT", "The step must tile each summary window and the windows must tile the trajectory.")
    size = width.numerator
    return [_window(row, mode, samples, first, first + size, step, scheme, charge)
            for first in range(0, count, size)]


def _first(row, path, level, direction, step, cutoff, charge):
    samples = []
    for index in range(len(path)):
        value = _sample(row, path, index, charge)
        samples.append((index, (value.lo, value.hi)))
    image = project_first_samples(samples, (level.lo, level.hi), direction)
    # Zero is the opening label. Even if a path subsequently dips below the
    # threshold and recrosses, an ongoing event cannot become a new first event.
    first = image["possible_first"]
    opening = 0 in first
    hits = [k for k in first if k]
    missed = image["nonattainment_possible"]
    certain = bool(hits) and not opening and not missed
    earliest = step * hits[0] if hits else None
    latest = step * hits[-1] if hits else None
    return {
        "opening": path[0].wire(), "opening_possible": opening,
        "opening_certain": opening and not hits and not missed,
        "nonattainment_possible": missed, "possible_first_indices": hits,
        "earliest_first_s": wire(earliest) if hits else None,
        "latest_first_s": wire(latest) if hits else None,
        "possible": bool(hits), "certain": certain,
        "timely_possible": bool(hits) and latest >= cutoff,
        "timely_certain": certain and earliest >= cutoff,
    }


def crossing(row, paths, weights, level, step, charge, *, lead=Q(0), lag=Q(0)):
    """Outer mass bounds from complete paths. A lead is measured from delivery.

    A single sampled path contributes its weight at most once. Unresolved
    crossings remain possible, without a witness of joint attainability
    across overlapping interval paths or a continuous-time passage claim.
    """
    direction = row["fields"]["direction"]
    _need(row, direction in ("up", "down") and isinstance(level, Box), "CROSSING",
          "Select an upward or downward crossing of a bounded level.")
    step = _step(row, step)
    _need(row, all(type(t) in (int, Q) and t >= 0 for t in (lead, lag)),
          "CLOCK", "Use nonnegative exact lead and publication lag.")
    lead, lag = Q(lead), Q(lag)
    cutoff = lead + lag
    _need(row, paths and len(paths) == len(weights), "WEIGHTS",
          "Provide one joint weight per complete path.")
    total = Q()
    for weight in weights:
        charge(row)
        _need(row, type(weight) in (int, Q) and 0 <= weight <= 1,
              "WEIGHTS", "Give nonnegative exact path probabilities.")
        _need(row, Q(weight).denominator.bit_length() <= MAX_BITS, "LIMIT", "A path weight is too large.")
        total += weight
        _need(row, total.denominator.bit_length() <= MAX_BITS, "LIMIT", "The exact weight sum is too large.")
    _need(row, total == 1, "WEIGHTS", "The joint weights must sum exactly to one.")
    count = len(paths[0])
    comparison = "at_or_above" if direction == "up" else "at_or_below"
    raw, timely = Box.point(Q()), Box.point(Q())
    records = []
    for i, (path, weight) in enumerate(zip(paths, weights, strict=True)):
        _need(row, count >= 2 and len(path) == count, "SUPPORT",
              "Use one opening and the same complete calendar for every path.")
        info = _first(row, path, level, comparison, step, cutoff, charge)
        charge(row, 2)
        weight = Q(weight)
        raw = raw + Box(weight if info["certain"] else Q(), weight if info["possible"] else Q())
        timely = timely + Box(weight if info["timely_certain"] else Q(), weight if info["timely_possible"] else Q())
        records.append({"index": i, "weight": wire(weight), **info})
    # Directed rounding for large intermediate masses can overrun one.
    probability = Box(Q(), Q(1))
    raw, timely = raw.intersect(probability), timely.intersect(probability)
    return timely, {
        "direction": direction, "comparison": comparison, "level": level.wire(),
        "step_s": wire(step), "lead_s": wire(lead), "publication_lag_s": wire(lag),
        "earliest_useful_s": wire(cutoff), "time_rule": "first_hit_time_minus_publication_lag_at_least_lead",
        "raw": raw.wire(), "timely": timely.wire(),
        "certain_mass": wire(raw.lo), "possible_mass": wire(raw.hi),
        "paths": records, "continuous_crossing_established": False, "joint_witness_established": False,
    }


def warning_benefit(row, event, charge):
    """Bound avoided loss within each possible first-hit history before mixing paths."""
    costs = {k: Q(x) for k, x in row["losses"].items()}
    silent = {"opening": Q(), "none": Q(), "late": costs["miss"], "timely": costs["miss"]}
    warning = {"opening": Q(), "none": costs["false_alarm"], "late": costs["late"], "timely": Q()}
    step, cutoff = Q(event["step_s"]), Q(event["earliest_useful_s"])
    total, by_path = Box.point(Q()), []
    for path in event["paths"]:
        charge(row, 4 + len(path["possible_first_indices"]))
        cases = set()
        if path["opening_possible"]:
            cases.add("opening")
        if path["nonattainment_possible"]:
            cases.add("none")
        for index in path["possible_first_indices"]:
            cases.add("timely" if index * step >= cutoff else "late")
        _need(row, bool(cases), "CROSSING", "No possible first-hit history remains")
        gains = [silent[key] - warning[key] for key in cases]
        benefit = Box(min(gains), max(gains))
        total = total + benefit * Q(path["weight"])
        by_path.append({"path": path["index"], "possible": sorted(cases), "weight": path["weight"],
                        "benefit": benefit.wire()})
    return total, {"silence": {k: wire(v) for k, v in silent.items()},
                   "warn": {k: wire(v) for k, v in warning.items()},
                   "benefit": total.wire(), "paths": by_path,
                   "meaning": "loss of silence minus loss of warning",
                   "population_loss_established": False}


def project_sensor(row, samples, step, scheme, charge, *, location, unit, calibration=None):
    """Project one simulated path at the issue clock, without opening readings.

    The sample clock below is the model's information cutoff. It makes no
    statement about custody or the actual delivery time of an observation.
    """
    clock = row.get("measurement", {})
    _need(row, row.get("operation") == "observe" and clock.get("format") == FORMAT,
          "SUPPORT", "Specify native measurement support on the prediction and the instrument.")
    step = _grid(row, samples, step, scheme)
    issue = clock["issue_utc_s"]
    _need(row, calibration is None or isinstance(calibration, Box),
          "CALIBRATION", "Supply a bounded native response domain.")
    try:
        charge(row)
        spans = measurement_operator.native_support(clock)
        point = clock["sampling"] == "instant"
        mode = "instant" if point else "mean"
        originals = []
        for start, end in spans:
            charge(row)
            first, stop = Q(start - issue) / step, Q(end - issue) / step
            _need(row, first.denominator == stop.denominator == 1 and 0 <= first <= stop < len(samples),
                  "SUPPORT", "Tile each native measurement interval on the forecast grid.")
            value = _window(row, mode, samples, int(first), int(stop), step, scheme, charge)
            _need(row, calibration is None or value.subset(calibration), "CALIBRATION",
                  f"The native prediction at {start} to {end} UTC seconds leaves the calibration domain.")
            trace = Trace.record("model_grid_projection", {
                "declaration": row["identity"], "grid": [int(first), int(stop)],
                "step_s": wire(step), "scheme": scheme,
                "calibration_domain": calibration.wire() if calibration is not None else None,
            })
            originals.append(Sample(Window(start, end), location, unit, "point" if point else mode,
                                    (value.lo, value.hi), ClockWindow(issue, issue), trace))
        charge(row, len(originals))
        receipt = measurement_operator.project(row, originals, side="model", location=location,
                                               unit=unit, cutoff=issue)
    except VerificationError as error:
        _need(row, False, "MEASUREMENT", error.message)
    _need(row, receipt["status"] == "CONDITIONAL", "MEASUREMENT",
          "The native instrument prediction lacks complete support.")
    return Box(*map(Q, receipt["bounds"])), receipt
