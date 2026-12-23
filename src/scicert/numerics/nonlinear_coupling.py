"""A posteriori enclosures for multirate continuous, piecewise-linear ODE trajectories.

In each state coordinate i, the verifier measures errors in units of its
positive scale w_i. On the convex source box it bounds the weighted max-norm
logarithmic norm by max_i(J_ii + sum_(j != i)|J_ij| w_j/w_i). This quantity
can be nonpositive for stiff dissipative systems. A Bernstein bound on the
coupled defect applies throughout every interval of the merged time grid.

Until the exact solution leaves the box, its error satisfies D+e <= mu*e+d.
For negative mu, a defect-dependent equilibrium limits error accumulation and
the terminal radius retains contraction. The whole-step tube protects early
times as well as the endpoint. Checking that it stays strictly inside the box
proves continuation to the next knot, using local existence and uniqueness
for polynomial fields. The host supplies the spatial model, initial enclosure,
and physical premises.
"""
from bisect import bisect_right
from fractions import Fraction
import re

from ..core.budget import Limits
from ..core.codec import decode, raw_digest
from ..core.errors import require
from ..core.types import unit_type
from .dynamics_certificates import _exp_upper, _polynomial_components, _polynomial_residual_bound
from .rational import format_q, rational


MODEL = "scicert-nonlinear-coupled-ode/1"
REQUEST = "scicert-multirate-enclosure-request/1"
WINDOW_REQUEST = "scicert-multirate-window-observable-request/1"
TRAJECTORY = "scicert-multirate-linear-trajectory/1"
LIMITS = Limits(bytes=300_000, nodes=30_000, string_chars=512, depth=20)
TIME = (0, 0, 1, 0, 0, 0, 0)
MAX_MERGED_STEPS = 256
_DIGEST = re.compile(r"sha256:[0-9a-f]{64}\Z")
_NAME = re.compile(r"[a-zA-Z][a-zA-Z0-9_.-]{0,79}\Z")


def _fields(x, keys):
    require(type(x) is dict and set(x) == set(keys), "NONLINEAR_COUPLING_FIELDS")


def _digest(x):
    require(type(x) is str and _DIGEST.fullmatch(x), "NONLINEAR_COUPLING_DIGEST")


def _name(x):
    require(type(x) is str and _NAME.fullmatch(x), "NONLINEAR_COUPLING_NAME")


def _q(x):
    return rational(x, 48)


def _vector(raw, n):
    require(type(raw) is list and len(raw) == n, "NONLINEAR_COUPLING_DIMENSION")
    return list(map(_q, raw))


def _bounds(raw):
    lo, hi = _vector(raw, 2)
    require(lo <= hi, "NONLINEAR_COUPLING_INTERVAL")
    return lo, hi


def _model(m):
    _fields(m, ("format", "spatial_scope", "time_datum", "time_unit", "states", "rhs"))
    require(m["format"] == MODEL and m["spatial_scope"] == "lumped-no-spatial-discretization" and
            m["time_unit"] == "s", "UNSUPPORTED_NONLINEAR_COUPLING_MODEL")
    _digest(m["time_datum"])
    states = m["states"]
    require(type(states) is list and 2 <= len(states) <= 6, "NONLINEAR_COUPLING_DIMENSION")
    names, units, scales, domains = [], [], [], []
    for s in states:
        _fields(s, ("name", "unit", "domain", "error_scale"))
        _name(s["name"])
        names.append(s["name"])
        units.append(unit_type(s["unit"]))
        lo, hi = _bounds(s["domain"])
        scale = _q(s["error_scale"])
        require(lo < hi and scale > 0, "NONLINEAR_COUPLING_DOMAIN")
        domains.append((lo, hi))
        scales.append(scale)
    n = len(states)
    require(len(set(names)) == n and type(m["rhs"]) is list and len(m["rhs"]) == n, "NONLINEAR_COUPLING_COMPONENTS")
    terms = []
    for i, row in enumerate(m["rhs"]):
        _fields(row, ("derivative_of", "terms"))
        require(row["derivative_of"] == names[i] and type(row["terms"]) is list and len(row["terms"]) <= 32,
                "NONLINEAR_COUPLING_EQUATION")
        formula = []
        for term in row["terms"]:
            _fields(term, ("coefficient", "unit", "powers"))
            p = term["powers"]
            require(type(p) is list and len(p) == n and all(type(k) is int and 0 <= k <= 5 for k in p)
                    and sum(p) <= 5, "UNSUPPORTED_NONLINEAR_COUPLING_DEGREE")
            expected_unit = tuple(units[i][k]-TIME[k]-sum(p[j]*units[j][k] for j in range(n)) for k in range(7))
            require(unit_type(term["unit"]) == expected_unit, "NONLINEAR_COUPLING_EQUATION_UNIT")
            _q(term["coefficient"])
            formula.append({"exponents": p, "coefficient": term["coefficient"]})
        terms.append(formula)
    equations, _ = _polynomial_components(terms, n)
    return names, scales, domains, equations


def _multiply(left, right):
    products = [a*b for a in left for b in right]
    return min(products), max(products)


def _power(box, k):
    lo, hi = box
    if k == 0:
        return Fraction(1), Fraction(1)
    lower, upper = sorted((lo**k, hi**k))
    return (Fraction(0) if k % 2 == 0 and lo <= 0 <= hi else lower), upper


def _logarithmic_norm(equations, domains, scales):
    rows = []
    for i, terms in enumerate(equations):
        derivative = [[Fraction(), Fraction()] for _ in domains]
        for powers, coefficient in terms.items():
            for j, order in enumerate(powers):
                if order == 0:
                    continue
                term = (coefficient*order, coefficient*order)
                for k, box in enumerate(domains):
                    term = _multiply(term, _power(box, powers[k] - (k == j)))
                derivative[j][0] += term[0]
                derivative[j][1] += term[1]
        row = derivative[i][1] + sum(max(abs(lo), abs(hi)) * scales[j]/scales[i]
                                     for j, (lo, hi) in enumerate(derivative) if j != i)
        rows.append(row)
    return max(rows)


def _grids(value, names, horizon):
    require(type(value) is list and len(value) == len(names), "NONLINEAR_COUPLING_GRID")
    grids = []
    for name, record in zip(names, value, strict=True):
        _fields(record, ("name", "knots"))
        times = record["knots"]
        require(record["name"] == name and type(times) is list and 2 <= len(times) <= MAX_MERGED_STEPS+1,
                "NONLINEAR_COUPLING_GRID")
        grid = list(map(_q, times))
        require(grid == sorted(set(grid)) and (grid[0], grid[-1]) == horizon, "NONLINEAR_COUPLING_HORIZON")
        grids.append(grid)
    merged = sorted(set().union(*grids))
    require(len(merged) <= MAX_MERGED_STEPS+1, "RESOURCE_LIMIT")
    return grids, merged


def _interpolate(grid, values, t):
    i = min(bisect_right(grid, t)-1, len(grid)-2)
    return values[i] + (t-grid[i])*(values[i+1]-values[i])/(grid[i+1]-grid[i])


def _outward(x):
    """Round positive propagated envelopes up; keep stored rationals bounded on long grids."""
    scale = 1 << 96
    return Fraction(-((-x.numerator*scale)//x.denominator), scale)


def _dissipative_step(damping, step, initial, defect):
    """Return the endpoint bound and right end of an affine step majorant.

    The comparison curve is equilibrium + (initial - equilibrium) * exp(-damping*t).
    When it decreases, it is convex and its endpoint is bounded using
    exp(-z) <= 1/(1+z). The chord is then an upper bound throughout the step.
    When it increases, its initial tangent and the equilibrium both bound it.
    """
    equilibrium = defect / damping
    if initial >= equilibrium:
        endpoint = _outward(equilibrium + (initial - equilibrium) / (1 + damping * step))
        return endpoint, endpoint

    tangent_end = initial + step * (defect - damping * initial)
    return _outward(min(equilibrium, tangent_end)), tangent_end


def _window_functional(target, states, horizon, scales):
    """Check a signed-weight observable and its result dimension before trajectory access."""
    _fields(target, ("name", "operation", "interval", "observable_unit", "result_unit", "terms", "maximum_absolute_error"))
    _name(target["name"])
    operation = target["operation"]
    require(operation in ("integral", "time_mean"), "UNSUPPORTED_NONLINEAR_COUPLING_OBSERVABLE")
    start, end = _bounds(target["interval"])
    require(horizon[0] <= start < end <= horizon[1], "NONLINEAR_COUPLING_OBSERVATION_WINDOW")
    unit = unit_type(target["observable_unit"])
    result_unit = tuple(x+y for x, y in zip(unit, TIME)) if operation == "integral" else unit
    require(unit_type(target["result_unit"]) == result_unit, "NONLINEAR_COUPLING_OBSERVABLE_UNIT")
    terms = target["terms"]
    names = [state["name"] for state in states]
    require(type(terms) is list and 1 <= len(terms) <= len(states), "NONLINEAR_COUPLING_OBSERVABLE_TERMS")
    used = {}
    for term in terms:
        _fields(term, ("state", "coefficient", "unit"))
        name = term["state"]
        require(type(name) is str and name in names and name not in used, "NONLINEAR_COUPLING_OBSERVABLE_TERMS")
        index = names.index(name)
        weight = _q(term["coefficient"])
        require(weight != 0, "NONLINEAR_COUPLING_OBSERVABLE_TERMS")
        require(unit_type(term["unit"]) == tuple(a-b for a,b in zip(unit, states[index]["unit"])),
                "NONLINEAR_COUPLING_OBSERVABLE_UNIT")
        used[name] = weight
    weights = [used.get(name, Fraction(0)) for name in names]
    # The dual norm uses absolute weights: reconstruction errors of two states
    # cannot be cancelled just because their reconstructed values cancel.
    dual_norm = sum(abs(weight)*scale for weight, scale in zip(weights, scales))
    return (start, end), weights, dual_norm


def _window_increment(t0, t1, left, right, interval, weights, dual_norm,
                      error_start, affine_error_end, tube_error):
    lo, hi = max(t0, interval[0]), min(t1, interval[1])
    if lo >= hi:
        return Fraction(0), Fraction(0)
    # Both the affine majorant and the constant whole-step radius can bound
    # the integral. Use the smaller bound after clipping to the requested window.
    fraction_at_midpoint = ((lo+hi)/2-t0)/(t1-t0)
    reconstruction = sum(w*(a+(b-a)*fraction_at_midpoint) for w,a,b in zip(weights,left,right))
    average_error = min(tube_error, error_start + (affine_error_end - error_start) * fraction_at_midpoint)
    return (hi-lo)*reconstruction, (hi-lo)*dual_norm*average_error


def verify_nonlinear_coupling(source: bytes, trajectory: bytes, *, request: bytes, expected_request_digest: str) -> dict:
    """Re-evaluate original model, host request and multirate candidate. No stored bounds are trusted."""
    _digest(expected_request_digest)
    m, ask, witness = (decode(raw, LIMITS) for raw in (source, request, trajectory))
    require(raw_digest(request) == expected_request_digest, "NONLINEAR_COUPLING_REQUEST_BINDING")
    names, scales, domains, equations = _model(m)
    n = len(names)
    require(type(ask) is dict and ask.get("format") in (REQUEST, WINDOW_REQUEST), "NONLINEAR_COUPLING_REQUEST")
    is_window = ask["format"] == WINDOW_REQUEST
    target_field = "window" if is_window else "endpoint"
    _fields(ask, ("format", "model_digest", "horizon", "initial_intervals", "component_grids", target_field))
    digest = raw_digest(source)
    require(ask["model_digest"] == digest, "NONLINEAR_COUPLING_MODEL_BINDING")
    horizon = _bounds(ask["horizon"])
    require(horizon[0] < horizon[1], "NONLINEAR_COUPLING_HORIZON")
    grids, merged = _grids(ask["component_grids"], names, horizon)
    operation_bound = (len(merged)-1)*sum((sum(powers)+1)**2 for eq in equations for powers in eq)
    require(operation_bound <= 300_000, "RESOURCE_LIMIT")
    target = ask[target_field]
    if is_window:
        window, weights, dual_norm = _window_functional(target, m["states"], horizon, scales)
        integral, integral_error = Fraction(), Fraction()
    else:
        _fields(target, ("name", "maximum_absolute_error"))
        require(target["name"] in names, "NONLINEAR_COUPLING_TARGET")
    tolerance = _q(target["maximum_absolute_error"])
    require(tolerance >= 0, "NONLINEAR_COUPLING_TARGET")
    initial = ask["initial_intervals"]
    require(type(initial) is dict and set(initial) == set(names), "NONLINEAR_COUPLING_INITIAL")
    initial = [_bounds(initial[name]) for name in names]
    _fields(witness, ("format", "model_digest", "request_digest", "interpolation", "components"))
    require(witness["format"] == TRAJECTORY and witness["model_digest"] == digest and
            witness["request_digest"] == expected_request_digest, "NONLINEAR_COUPLING_CANDIDATE_BINDING")
    require(witness["interpolation"] == "continuous-linear-per-component", "UNSUPPORTED_NONLINEAR_COUPLING_INTERPOLATION")
    require(type(witness["components"]) is list and len(witness["components"]) == n, "NONLINEAR_COUPLING_COMPONENTS")
    values = []
    for i, row in enumerate(witness["components"]):
        _fields(row, ("name", "unit", "knots", "values"))
        require(row["name"] == names[i] and unit_type(row["unit"]) == unit_type(m["states"][i]["unit"]),
                "NONLINEAR_COUPLING_STATE_BINDING")
        require(row["knots"] == ask["component_grids"][i]["knots"], "NONLINEAR_COUPLING_GRID")
        values.append(_vector(row["values"], len(grids[i])))

    error = max(abs(v-values[i][0])/scales[i] for i in range(n) for v in initial[i])
    mu = _logarithmic_norm(equations, domains, scales)
    component_steps = [len(g)-1 for g in grids]
    result = {"format": "scicert-nonlinear-coupled-enclosure/1", "model_digest": digest,
              "request_digest": expected_request_digest, "trajectory_digest": raw_digest(trajectory),
              "spatial_scope": m["spatial_scope"], "time_datum": m["time_datum"], "time_unit": m["time_unit"],
              "horizon": ask["horizon"], "weighted_logarithmic_norm_upper": format_q(mu),
              "state_order": names, "state_error_scales": [format_q(s) for s in scales],
              "component_steps": component_steps, "union_intervals": len(merged)-1,
              "stages": [], "endpoint": None, "tolerance_met": None, "continuous_enclosure_established": False,
              "integrator_execution_established": False, "spatial_discretization_error_included": False,
              "native_proof_established": False, "empirical_qualification_established": False}
    if is_window:
        result.update(window=None, window_observable_established=False, stationary_or_long_time_limit_established=False)
    left = [v[0] for v in values]
    for t0, t1 in zip(merged[:-1], merged[1:], strict=True):
        step = t1-t0
        right = [_interpolate(grid, v, t1) for grid, v in zip(grids, values, strict=True)]
        component_defects = [_polynomial_residual_bound(eq, left, right, i, step)[0]
                             for i, eq in enumerate(equations)]
        defect = max(component_defects[i]/scales[i] for i in range(n))
        if mu < 0:
            endpoint_error, affine_error_end = _dissipative_step(-mu, step, error, defect)
            tube_error = max(error, endpoint_error)
        else:
            # An exact-zero trajectory needs no growth calculation.
            z = mu*step
            if z >= 18 and (error or defect):
                return {**result, "status": "INCONCLUSIVE_STABILITY_BOUND", "first_unverified_interval": [format_q(t0),format_q(t1)]}
            if z and (error or defect):
                amplification = _exp_upper(z, 16)
                endpoint_error = _outward(error*amplification + defect*(amplification-1)/mu)
            else:
                endpoint_error = _outward(error + step*defect)
            # The convex nondecreasing comparison curve is below its chord.
            affine_error_end = tube_error = endpoint_error
        radius = [tube_error*s for s in scales]
        tube = [[min(a,b)-r, max(a,b)+r] for a,b,r in zip(left,right,radius, strict=True)]
        inside = all(lo < a and b < hi for (a,b),(lo,hi) in zip(tube, domains, strict=True))
        stage = {"interval": [format_q(t0), format_q(t1)],
                 "defect_upper_by_component": list(map(format_q, component_defects)),
                 "weighted_defect_upper": format_q(defect), "weighted_error_upper": format_q(tube_error),
                 "reconstruction_tube": [[format_q(lo), format_q(hi)] for lo, hi in tube],
                 "domain_interior_checked": inside}
        if mu < 0:
            stage["weighted_endpoint_error_upper"] = format_q(endpoint_error)
        result["stages"].append(stage)
        if not inside:
            return {**result, "status": "INCONCLUSIVE_DOMAIN", "first_unverified_interval": [format_q(t0),format_q(t1)]}
        if is_window:
            area, allowance = _window_increment(
                t0, t1, left, right, window, weights, dual_norm, error, affine_error_end, tube_error,
            )
            integral += area
            integral_error += allowance
            require(all(max(abs(v.numerator).bit_length(), v.denominator.bit_length()) <= 8192
                        for v in (integral, integral_error)), "RESOURCE_LIMIT")
        left, error = right, endpoint_error
    if is_window:
        duration = window[1]-window[0]
        divisor = duration if target["operation"] == "time_mean" else 1
        center, radius = integral/divisor, integral_error/divisor
        met = radius <= tolerance
        result.update(status="ENCLOSURE_WITHIN_TOLERANCE" if met else "ENCLOSURE_TOO_WIDE",
                      continuous_enclosure_established=True, window_observable_established=True, tolerance_met=met,
                      window={**target, "duration": format_q(duration), "reconstructed_integral":format_q(integral),
                              "integrated_error_upper":format_q(integral_error), "candidate":format_q(center),
                              "absolute_error_upper":format_q(radius), "lower":format_q(center-radius), "upper":format_q(center+radius)})
        return result
    i = names.index(target["name"])
    radius = error*scales[i]
    met = radius <= tolerance
    result.update(status="ENCLOSURE_WITHIN_TOLERANCE" if met else "ENCLOSURE_TOO_WIDE", continuous_enclosure_established=True,
                  tolerance_met=met, endpoint={"name":names[i], "time":format_q(horizon[1]), "unit":m["states"][i]["unit"],
                  "lower":format_q(left[i]-radius), "upper":format_q(left[i]+radius),
                  "candidate":format_q(left[i]), "absolute_error_upper":format_q(radius), "maximum_absolute_error":format_q(tolerance)})
    return result
