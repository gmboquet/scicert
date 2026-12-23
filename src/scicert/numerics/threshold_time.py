"""First threshold attainment of a checked multirate ODE on a finite horizon."""
from fractions import Fraction

from ..core.codec import decode, raw_digest
from ..core.errors import require
from ..core.types import unit_type
from . import nonlinear_coupling as ode
from .rational import format_q, rational

REQUEST = "scicert-first-threshold-time/1"


def _first_nonnegative(a, b, t0, t1, *, budget=None):
    """Earliest nonnegative value of the linear interpolant, including equality."""
    if a >= 0:
        return t0
    if b >= 0:
        if budget is not None:
            length = budget.fraction(t1 - t0)
            rise = budget.fraction(b - a)
            return budget.fraction(t0 + budget.fraction(budget.fraction(length * -a) / rise))
        return t0 + (t1 - t0) * (-a) / (b - a)
    return None


def _derivative_range(polynomial, box):
    low = high = Fraction()
    for powers, coefficient in polynomial.items():
        term = (coefficient, coefficient)
        for interval, exponent in zip(box, powers, strict=True):
            term = ode._multiply(term, ode._power(interval, exponent))
        low += term[0]
        high += term[1]
    return low, high


def verify_threshold_time(model, trajectory, *, trajectory_request, request, expected_request_digest):
    result, _ = _threshold_with_enclosure(model, trajectory, trajectory_request=trajectory_request,
                                          request=request, expected_request_digest=expected_request_digest)
    return result


def _threshold_with_enclosure(model, trajectory, *, trajectory_request, request, expected_request_digest):
    """Enclose the earliest t with a named state >= (or <=) a physical threshold.

    The whole-step error radius covers the ODE enclosure's interior.
    Adding/subtracting that radius to the verified linear interpolant gives
    straight-line upper and lower envelopes. Before the upper envelope can
    reach the threshold, no trajectory can reach it. When the lower envelope
    reaches it, all trajectories have done so by continuity.
    """
    q = decode(request, ode.LIMITS)
    require(type(request) is bytes and raw_digest(request) == expected_request_digest, "THRESHOLD_REQUEST_BINDING")
    require(type(q) is dict and set(q) == {"format","model","trajectory_request","state","unit","threshold",
            "direction","maximum_time_width"} and q["format"] == REQUEST
            and q["model"] == raw_digest(model) and q["trajectory_request"] == raw_digest(trajectory_request),
            "THRESHOLD_REQUEST")
    unit_type(q["unit"])
    require(q["direction"] in ("at-or-above", "at-or-below") and type(q["state"]) is str, "THRESHOLD_GUARD")
    level, width = ode._q(q["threshold"]), ode._q(q["maximum_time_width"])
    require(width >= 0, "THRESHOLD_TIME_TOLERANCE")
    spec = decode(trajectory_request, ode.LIMITS)
    enclosure = ode.verify_nonlinear_coupling(model, trajectory, request=trajectory_request,
                                               expected_request_digest=q["trajectory_request"])
    m = decode(model, ode.LIMITS)
    names, scales, _, rhs = ode._model(m)
    require(q["state"] in names, "THRESHOLD_STATE")
    i = names.index(q["state"])
    require(unit_type(q["unit"]) == unit_type(m["states"][i]["unit"]), "THRESHOLD_UNIT")
    result = {"format":"scicert-first-threshold-result/1", "request":expected_request_digest,
              "trajectory_request":q["trajectory_request"], "model":q["model"], "trajectory":raw_digest(trajectory),
              "state":q["state"], "unit":q["unit"], "direction":q["direction"], "threshold":q["threshold"],
              "time_unit":enclosure["time_unit"], "time_datum":enclosure["time_datum"], "horizon":enclosure["horizon"],
              "underlying_enclosure_status":enclosure["status"], "first_attainment_interval":None,
              "all_trajectories_attain":False, "all_trajectories_stay_outside":False,
              "transversal_crossing_proved":False, "time_width_within_tolerance":None,
              "reset_or_regime_switch_applied":False, "empirical_qualification_established":False,
              "native_proof_established":False}
    if not enclosure["continuous_enclosure_established"]:
        return {**result, "status":"OPEN", "reason":enclosure["status"]}, enclosure
    direction = 1 if q["direction"] == "at-or-above" else -1
    horizon = tuple(map(rational, enclosure["horizon"]))
    initial = sorted(direction*(rational(v)-level) for v in spec["initial_intervals"][q["state"]])
    row = decode(trajectory, ode.LIMITS)["components"][i]
    knots, values = list(map(rational,row["knots"])), list(map(rational,row["values"]))
    earliest = horizon[0] if initial[1] >= 0 else None
    certain = horizon[0] if initial[0] >= 0 else None
    slopes = []
    for stage in enclosure["stages"]:
        t0, t1 = map(rational, stage["interval"])
        if certain is not None:
            break
        radius = rational(stage["weighted_error_upper"]) * scales[i]
        y0, y1 = (direction*(ode._interpolate(knots,values,t)-level) for t in (t0,t1))
        if earliest is None:
            earliest = _first_nonnegative(y0+radius, y1+radius, t0, t1)
        certain = _first_nonnegative(y0-radius, y1-radius, t0, t1)
        if earliest is not None:
            box = [tuple(map(rational,pair)) for pair in stage["reconstruction_tube"]]
            lo, hi = _derivative_range(rhs[i], box)
            slopes.append(lo if direction == 1 else -hi)
    if earliest is None:
        return {**result, "status":"NO_ATTAINMENT_ON_HORIZON", "all_trajectories_stay_outside":True}, enclosure
    if certain is None:
        return {**result, "status":"OPEN", "reason":"ATTAINMENT_NOT_GUARANTEED",
                "earliest_possible_time_lower_bound":format_q(earliest)}, enclosure
    return {**result, "status":"ATTAINMENT_ENCLOSED", "all_trajectories_attain":True,
            "first_attainment_interval":[format_q(earliest),format_q(certain)],
            "time_width_within_tolerance":certain-earliest <= width,
            "transversal_crossing_proved":initial[1] < 0 and bool(slopes) and min(slopes) > 0}, enclosure
