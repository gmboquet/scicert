"""Conditional scalar forward/backward Euler requests from a typed balance.

There is no evidence read and no claim of physical applicability. Only a
fixed smooth autonomous box with known constant forcing can take this route.
"""

from fractions import Fraction as Q
from operator import add, mul, sub, truediv

from .compiler import digest
from .exact_wire import format_rational as wire, parse_rational as read

_OPS = {"+": add, "-": sub, "*": mul, "/": truediv}


class Unavailable(Exception):
    pass


def _bounded(q):
    if max(q.numerator.bit_length(), q.denominator.bit_length()) > 4096:
        raise Unavailable("OPEN_EXACT_ARITHMETIC_LIMIT")
    return q


def _point(band):
    if not band or band[0] != band[1]:
        raise Unavailable("OPEN_NONPOINT_COEFFICIENT")
    return read(band[0])


def _field(model, law, request):
    if request["jacobian"] is None or law["cuts"] or model["boundary_contract"]["transitions"]["guarded_segments"]:
        raise Unavailable("OPEN_EVENT_OR_NONSMOOTH_FIELD")
    ranges = request["enclosure"]
    if ranges["status"] != "CONDITIONAL_LOCAL_RANGES" or not ranges["roots_si"][0]:
        raise Unavailable("OPEN_RATE_RANGE")
    data = request["expression"]
    if len(data["terms"]) > 512:
        raise Unavailable("OPEN_SCALAR_TERM_BUDGET")
    constants = {}
    for port in model.get("parameter_contracts", []):
        if port["value_status"] == "SOURCE_LITERAL_IN_RANGE" and port["spatial_status"] == "COMMON_MODEL_SUPPORT":
            constants["parameter", port["port_name"]] = _point(port["value_si"])
    for term in law["terms"]:
        if term.get("flux_kind") == "interface":
            raise Unavailable("OPEN_COUPLED_TRACE")
        if term.get("flux_kind") == "flux" and len(term.get("rate_calendar", [])) == 1:
            constants["input", term["port_name"]] = _point(term["rate_calendar"][0]["value_si"])
    slope, derivative = (Q(0), Q(0)), None
    for col, bound in zip(data["columns"], ranges["partials_si"], strict=True):
        var = data["terms"][col["variable"]]
        key = var["role"], var["name"]
        if key == ("state", law["storage_name"]):
            if bound["partials"][0] is None:
                raise Unavailable("OPEN_SLOPE_RANGE")
            slope = tuple(map(read, bound["partials"][0]))
            derivative = col["partials"][0]
        elif var["role"] != "state_rate" and key not in constants:
            raise Unavailable("OPEN_FORCING_OR_ADDITIONAL_STATE")
    magnitude = max(abs(read(x)) for x in ranges["roots_si"][0])
    curvature = _bounded(magnitude * max(map(abs, slope)))

    def field(x):
        values = []
        for term in data["terms"]:
            op = term["op"]
            if op == "variable":
                role = term["role"]
                if role == "state":
                    value = x
                elif role == "state_rate":
                    # The RHS and its state partial are independent of this residual-only variable.
                    value = Q(0)
                else:
                    value = constants[role, term["name"]]
            elif op == "literal":
                value = read(term["value_si"])
            else:
                a, b = (values[i] for i in term["operands"])
                if op == "/" and b == 0:
                    raise Unavailable("OPEN_DIVISOR_SEPARATION")
                value = _OPS[op](a, b)
            values.append(_bounded(value))
        return values[data["roots"][0]], Q(0) if derivative is None else values[derivative]

    return field, slope, curvature


def _implicit(field, x, h, limits, interval, inverse, trial, budget):
    z = x
    for _ in range(limits["limit"]):
        if budget[0] == 0:
            return None, "REJECT_ITERATION_BUDGET"
        budget[0] -= 1
        f, df = field(z)
        if limits["solver"] == "newton":
            jac = 1 - h*df
            if jac == 0:
                return None, "REJECT_SINGULAR_ITERATION"
            candidate = _bounded(z - (z - x - h*f)/jac)
        else:
            candidate = _bounded(x + h*f)
        row = {"from_si": wire(z), "to_si": wire(candidate)}
        trial["iterations"].append(row)
        if not interval[0] <= candidate <= interval[1]:
            row["status"] = "REJECT_OUTSIDE_DOMAIN"
            return None, row["status"]
        z = candidate
        residual = abs(_bounded(z - x - h*field(z)[0]))
        error = _bounded(residual * inverse)
        row.update(residual_si=wire(residual), algebraic_error_si=wire(error))
        if residual <= limits["residual"] and error <= limits["algebraic_error"]:
            row["status"] = "CONDITIONAL_STOP"
            return (z, error), None
        row["status"] = "CONTINUE_OR_REJECT"
    return None, "REJECT_ITERATION_LIMIT"


def _attempt(field, interval, slope, curvature, x, radius, start, h, options, trial, budget):
    implicit = options["scheme"] == "backward_euler"
    lo, hi = slope
    defect = _bounded(h*h*curvature/2)
    trial["local_defect_si"] = wire(defect)
    if implicit:
        lower = 1 - h*hi
        trial["implicit_jacobian_lower"] = wire(lower)
        if lower <= 0:
            return None, "REJECT_OPEN_INVERSE_BOUND"
        amplification = _bounded(1 / lower)
        trial["inverse_bound"] = wire(amplification)
        result, reason = _implicit(field, x, h, options["nonlinear"], interval, amplification, trial, budget)
        if reason:
            return None, reason
        new, algebraic = result
        error = _bounded(amplification * (radius + defect) + algebraic)
    else:
        amplification = max(abs(1 + h*lo), abs(1 + h*hi))
        trial["amplification"] = wire(amplification)
        new = _bounded(x + h*field(x)[0])
        trial["candidate_si"] = wire(new)
        if hi <= 0 and amplification > 1:
            return None, "REJECT_DISSIPATIVE_INSTABILITY"
        error = _bounded(amplification * radius + defect)
    trial.update(amplification=wire(amplification), candidate_si=wire(new), end_error_si=wire(error))
    if not interval[0] <= new <= interval[1]:
        return None, "REJECT_OUTSIDE_DOMAIN"
    if error > options["state_error"]:
        return None, "REJECT_STATE_BUDGET"
    interior = _bounded(max(radius, error) + h*h*curvature/8)
    trial.update(linear_error_si=wire(interior), start_error_si=wire(radius), start_value_si=wire(x))
    return (new, error), None


def scalar_plan(model, law, request, span, step, options, budget, update_identity):
    attempts, accepted = [], []
    result = {"attempts": attempts, "accepted": accepted, "status": "OPEN_TIME_PROPAGATION",
              "basis": request["identity"], "scope": "conditional_fixed_autonomous_scalar_si"}
    work = [min(budget, 512)]
    try:
        if len(model["conservation"]) != 1:
            raise Unavailable("OPEN_MULTISTATE_METHOD")
        field, slope, curvature = _field(model, law, request)
        domain = tuple(map(read, law["opening"]["admissible_si"]))
        if field(domain[0])[0] < 0 or field(domain[1])[0] > 0:
            raise Unavailable("OPEN_INVARIANT_INTERVAL")
        x = _point(law["opening"]["value_si"])
        result.update(slope_s_inverse=list(map(wire, slope)), curvature_bound_si=wire(curvature),
                      domain_si=list(map(wire, domain)), invariant="CONDITIONAL_INWARD_ENDPOINTS")
        start, radius, previous = span.start, Q(0), update_identity
        while start < span.end:
            h = min(step, span.end - start)
            for refinement in range(options["halvings"] + 1):
                if work[0] == 0 or len(attempts) >= 128:
                    raise Unavailable("OPEN_STEP_BUDGET")
                work[0] -= 1
                trial = {"from_s": wire(start), "to_s": wire(start+h), "step_s": wire(h),
                         "halvings": refinement, "parent": previous, "iterations": []}
                attempts.append(trial)
                try:
                    update, reason = _attempt(field, domain, slope, curvature, x, radius,
                                              start, h, options, trial, work)
                except Unavailable as problem:
                    trial["status"] = str(problem)
                    trial["identity"] = digest(trial)
                    raise
                trial["status"] = reason or "CONDITIONAL_STEP"
                trial["identity"] = digest(trial)
                if update is not None:
                    x, radius = update
                    start += h
                    previous = trial["identity"]
                    accepted.append(len(attempts)-1)
                    break
                h /= 2
            else:
                raise Unavailable("OPEN_REJECTED_STEP")
        result["status"] = "CONDITIONAL_COMPLETE_GRID"
    except Unavailable as reason:
        result["status"] = str(reason)
    result["work"] = min(budget, 512) - work[0]
    return result
