"""Uniform same-problem Euler error bounds for constant affine systems.

For x' = A x + b the velocity satisfies v' = A v. With nonpositive
logarithmic infinity norm, ||v(t)|| <= ||v(0)|| and ||x''(t)|| <=
||A|| ||v(0)||. Taylor expansion at the left (forward) or right (backward)
endpoint bounds each step defect by h² ||A|| ||v(0)|| / 2. Nonexpansive
updates propagate at most the sum of these defects. For a left rectangle
mean, integrating the within-cell velocity bound adds h ||v(0)|| / 2.

Each interval encloses a constant value for the full trajectory. These
bounds compare a realization with its own discretization. They do not
enclose the spread between realizations or establish a physical domain.
"""
from fractions import Fraction as Q

from .exact_wire import format_rational as wire


MAX_STATES = 8
MAX_BITS = 4096
MAX_WORK = 2**63 - 1


class _Open(Exception):
    """A finite estimate cannot be supplied for the requested scope."""


def _bounded(q):
    if max(q.numerator.bit_length(), q.denominator.bit_length()) > MAX_BITS:
        raise _Open("OPEN_AFFINE_ARITHMETIC")
    return q


def _vector(values, size):
    if type(values) is not tuple or len(values) != size:
        raise _Open("OPEN_AFFINE_SYSTEM")


def _band(pair):
    _vector(pair, 2)
    if any(type(q) is not Q for q in pair) or _bounded(pair[0]) > _bounded(pair[1]):
        raise _Open("OPEN_AFFINE_SYSTEM")


def _matrix_size(system):
    states = getattr(system, "states", None)
    if type(states) is not tuple or not 1 <= len(states) <= MAX_STATES:
        raise _Open("OPEN_AFFINE_SYSTEM")
    size = len(states)
    for key in ("matrix", "bias", "opening"):
        _vector(getattr(system, key, None), size)
    for row in system.matrix:
        _vector(row, size)
    for row in (*system.matrix, system.bias, system.opening):
        for pair in row:
            _band(pair)
    return size


def _bounds(system, step):
    logarithmic, operator, forward, speed = [], [], [], []
    for i, row in enumerate(system.matrix):
        off = Q(0)
        low, high = system.bias[i]
        for j, (entry, initial) in enumerate(zip(row, system.opening, strict=True)):
            if j != i:
                off = _bounded(off + max(map(abs, entry)))
            # Preserve cancellation with the bias before taking absolute
            # values. Endpoint products cover both signs of each factor.
            products = [_bounded(a * x) for a in entry for x in initial]
            low = _bounded(low + min(products))
            high = _bounded(high + max(products))
        diagonal = row[i]
        logarithmic.append(_bounded(diagonal[1] + off))
        operator.append(_bounded(max(map(abs, diagonal)) + off))
        shift = max(abs(_bounded(1 + step * a)) for a in diagonal)
        forward.append(_bounded(shift + step * off))
        speed.append(max(abs(low), abs(high)))
    return max(logarithmic), max(operator), max(forward), max(speed)


def estimate(system, scheme, step, horizon):
    """Estimate one complete uniform grid without advancing or opening data.

    Work is a dense arithmetic cost model, independent of the number of
    coefficient realizations. Count a matrix product and vector update
    for forward Euler. Charge implicit elimination, triangular solution,
    residual recomputation and two vector operations on every step.
    """
    reasons, stability = [], {}
    assumptions = [
        "All states share a coherent physical scale and time is measured in seconds.",
        "The same constant A, b and initial state in the supplied intervals define both trajectories.",
        "The affine law holds on the entire domain without switching, clipping or omitted forcing.",
        "Use simultaneous exact rational updates. The mean uses left rectangles of the state.",
    ]
    result = {"exclusions": reasons, "work": 0, "stability": stability, "assumptions": assumptions,
              "endpoint_error": None, "mean_error": None}
    try:
        if scheme not in ("euler", "backward_euler"):
            raise _Open("OPEN_AFFINE_SCHEME")
        size = _matrix_size(system)
        if any(type(t) is not Q or _bounded(t) <= 0 for t in (step, horizon)):
            raise _Open("OPEN_AFFINE_GRID")
        count = horizon / step
        if count.denominator != 1:
            raise _Open("OPEN_AFFINE_GRID")
        implicit = scheme == "backward_euler"
        cost = size**3 + 2 * size**2 + 2 * size if implicit else size**2 + size
        if count.numerator > MAX_WORK // cost:
            raise _Open("OPEN_AFFINE_WORK")
        result["work"] = count.numerator * cost
        stability.update(steps=count.numerator, work_per_step=cost, norm="infinity",
                         work_unit="dense_rational_arithmetic", scheme=scheme)
        mu, norm, forward, speed = _bounds(system, step)
        stability.update(logarithmic_norm_upper_per_s=wire(mu), operator_norm_upper_per_s=wire(norm),
                         initial_rate_upper_si=wire(speed), stiffness_indicator=wire(_bounded(step * norm)),
                         continuous_nonexpansiveness_established=mu <= 0)
        if mu > 0:
            reasons.append("OPEN_CONTINUOUS_STABILITY")
        if implicit:
            # For B = I-hA, the smallest row margin of B is at least
            # 1-h*mu. At a maximum component, ||Bx|| >= margin ||x||.
            margin = _bounded(1 - step * mu)
            stability["diagonal_dominance_margin"] = wire(margin)
            update = _bounded(1 / margin) if margin > 0 else None
            assumptions.append("Solve each realized linear system directly in exact rationals and independently "
                               "recompute a zero residual before accepting the step.")
            if update is None or update > 1:
                reasons.append("OPEN_RESOLVENT_STABILITY")
        else:
            update = forward
            if update > 1:
                reasons.append("OPEN_EULER_STABILITY")
        stability.update(step_norm_upper=wire(update) if update is not None else None,
                         discrete_nonexpansiveness_established=update is not None and update <= 1)
        if not reasons:
            defect_rate = _bounded(norm * speed)
            endpoint = _bounded(_bounded(horizon * step / 2) * defect_rate)
            mean = _bounded(endpoint + _bounded(step * speed / 2))
            result.update(endpoint_error=endpoint, mean_error=mean)
    except _Open as error:
        reasons.append(str(error))
    return result
