"""Direct simultaneous Euler updates for a checked, nonexpansive affine selection.

The grid arithmetic is exact. Enclosures compare a trajectory to its own
discretization under the selected constant-coefficient assumptions. The same
guard, closure and inventory checks still apply to every grid and path.
"""
from fractions import Fraction as Q

from . import affine_operator, affine_stability
from .compiler import digest
from .exact_wire import format_rational as wire, parse_rational
from .graph_arithmetic import Box, MAX_BITS


def _need(*args, **kwargs):
    from .graph_dynamics import need
    need(*args, **kwargs)


def _candidate(model, selection, scheme, h, elapsed):
    site = model.method
    choice = selection.get("choice") if type(selection) is dict else None
    _need(site, type(choice) is dict and selection["status"] == "CONDITIONAL_CHOICE"
          and selection["system"] == model.solve["identity"] and selection["method"] == site["identity"]
          and choice["scheme"] == scheme and scheme in ("euler", "backward_euler")
          and model.iterations == 1, "AFFINE_SELECTION", "Use the selected direct affine scheme and solve")
    if elapsed == 0:
        _need(site, digest({k: v for k, v in selection.items() if k != "identity"}) == selection["identity"],
              "AFFINE_SELECTION", "The selected grid contract has changed")
    horizon = parse_rational(selection["requested"]["horizon_s"])
    _need(site, type(h) in (Q, int) and type(elapsed) in (Q, int) and h > 0 and elapsed >= 0
          and h in (parse_rational(choice["step_s"]), parse_rational(choice["coarser_step_s"]))
          and elapsed + h <= horizon and elapsed % h == 0,
          "AFFINE_GRID", "Follow the two selected uniform grids within the requested horizon")
    candidate = next((row for row in selection["candidates"]
                      if row["scheme"] == scheme and row["step_s"] == wire(Q(h))), None)
    _need(site, candidate is not None and "endpoint_error_si" in candidate, "AFFINE_GRID",
          "The selected grid lacks a nonexpansive error bound")
    return candidate, horizon


def _realize(model, inputs, candidate, scheme, h, horizon):
    """Re-extract the original system, then substitute just the admitted realization."""
    site = model.solve
    n = len(model.states)
    model.charge(site, len(model.rows) + n * n)
    try:
        original = affine_operator.derive(model.rows, site)
        _need(site, tuple(model.states) == original.states, "AFFINE_ORDER",
              "The solve and its affine operator must use the same state order")
        # A retrospective change to a range or scheme may erase the error
        # premise even when the single realized trajectory happens to be stable.
        trial = affine_stability.estimate(original, scheme, h, horizon)
        _need(model.method, not trial["exclusions"] and trial["stability"] == candidate["stability"]
              and wire(trial["endpoint_error"]) == candidate["endpoint_error_si"],
              "AFFINE_STABILITY", "The declared system no longer supports this grid's stability or error bound",
              exclusions=trial["exclusions"])
        rows = {}
        for source in original.sources:
            model.charge(site)
            row = model.rows[source.name]
            sample = inputs.get(source.name)
            lo, hi = source.range_si
            _need(row, type(sample) is Box and lo <= sample.lo == sample.hi <= hi, "AFFINE_RANGE",
                  "Use an exact point inside the time-constant range selected for this trajectory",
                  range_si=row["range_si"])
            if lo != hi:
                rows[source.name] = {**row, "range_si": sample.wire()}
        system = affine_operator.derive({**model.rows, **rows}, site) if rows else original
    except affine_operator.Unsupported as error:
        _need(model.rows.get(error.node, site), False, "AFFINE_" + error.code, error.detail)
    return system, trial


def _solve(matrix, rhs, exact, site):
    """Gaussian elimination with bounded fractions and deterministic row pivots."""
    n = len(rhs)
    a = [[*row, value] for row, value in zip(matrix, rhs, strict=True)]
    for j in range(n):
        pivot = max(range(j, n), key=lambda i: abs(a[i][j]))
        _need(site, a[pivot][j] != 0, "AFFINE_SINGULAR", "The implicit system is singular")
        a[j], a[pivot] = a[pivot], a[j]
        for i in range(j + 1, n):
            scale = exact(a[i][j] / a[j][j])
            for k in range(j + 1, n + 1):
                a[i][k] = exact(a[i][k] - exact(scale * a[j][k]))
    x = [Q()] * n
    for i in reversed(range(n)):
        value = a[i][n]
        for j in range(i + 1, n):
            value = exact(value - exact(a[i][j] * x[j]))
        x[i] = exact(value / a[i][i])
    return x


def _update(model, matrix, bias, old, h, scheme):
    def exact(value):
        model.charge(model.solve)
        _need(model.method, max(value.numerator.bit_length(), value.denominator.bit_length()) <= MAX_BITS,
              "AFFINE_LIMIT", "Exact update exceeds the rational bit budget", max_bits=MAX_BITS)
        return value

    def rate(i, point):
        value = bias[i]
        for a, x in zip(matrix[i], point, strict=True):
            value = exact(value + exact(a * x))
        return value

    if scheme == "euler":
        return [exact(x + exact(h * rate(i, old))) for i, x in enumerate(old)]

    # (I - h A) x_next = x_old + h b. The checked logarithmic norm
    # yields a positive row margin even if h ||A|| is much larger than one.
    lhs = [[exact(int(i == j) - exact(h * a)) for j, a in enumerate(row)]
           for i, row in enumerate(matrix)]
    rhs = [exact(x + exact(h * b)) for x, b in zip(old, bias, strict=True)]
    new = _solve(lhs, rhs, exact, model.method)
    # Recompute in the original operator, independently of the eliminated rows.
    for i, x in enumerate(new):
        residual = exact(exact(x - old[i]) - exact(h * rate(i, new)))
        _need(model.equations[model.states[i]], residual == 0, "AFFINE_RESIDUAL",
              "Direct implicit solve has a nonzero exact residual", residual_si=wire(residual))
    return new


def advance(model, inputs, grid, continuous, h, scheme, elapsed, selection):
    """Advance one exact grid step and enclose every intervening physical state."""
    candidate, horizon = _candidate(model, selection, scheme, h, elapsed)
    h, elapsed = Q(h), Q(elapsed)
    system, trial = _realize(model, inputs, candidate, scheme, h, horizon)
    _need(model.solve, all(lo == hi for row in (*system.matrix, system.bias, system.opening)
                           for lo, hi in row), "AFFINE_RANGE",
          "Exact elimination requires point coefficients and opening values")
    matrix = [[lo for lo, hi in row] for row in system.matrix]
    bias = [lo for lo, hi in system.bias]
    opening = [lo for lo, hi in system.opening]
    keys = system.states
    _need(model.solve, set(grid) == set(continuous) == set(keys)
          and all(type(grid[k]) is Box and grid[k].lo == grid[k].hi
                  and type(continuous[k]) is Box for k in keys),
          "AFFINE_GRID", "Use every simultaneous grid state as an exact point")
    old = [grid[key].lo for key in keys]
    _need(model.solve, elapsed != 0 or old == opening and continuous == grid, "AFFINE_OPENING",
          "Start the chosen grid at its own realized opening")
    updated = _update(model, matrix, bias, old, h, scheme)
    new = {key: Box.point(x) for key, x in zip(keys, updated, strict=True)}

    # Nonexpansive propagation sums a uniform local defect. The bound at
    # elapsed+h scales with the number of steps taken, including this step.
    stop = elapsed + h
    speed = parse_rational(trial["stability"]["initial_rate_upper_si"])
    radius = trial["endpoint_error"] * stop / horizon
    # Variation of constants gives ||x(t)||_inf <= ||x0||_inf + t ||b||_inf.
    # For a Metzler A and nonnegative opening and forcing, exp(t A) is
    # nonnegative. Preserve that face even for a very loose stiff-step bound.
    positive = (min(opening) >= 0 and min(bias) >= 0
                and all(a >= 0 for i, row in enumerate(matrix) for j, a in enumerate(row) if i != j))
    cap = max(map(abs, opening)) + stop * max(map(abs, bias))
    invariant = Box(0 if positive else -cap, cap)
    deviation = Box(-radius, radius)
    padding = Box(-h * speed / 2, h * speed / 2)
    endpoint, tube = {}, {}
    for key in keys:
        model.charge(model.solve, 10)
        endpoint[key] = (new[key] + deviation).intersect(invariant)
        _need(model.equations[key], endpoint[key] is not None, "AFFINE_ENCLOSURE",
              "The endpoint estimate misses the continuous invariant")
        # Every time in the step lies within h/2 of one of the two endpoints.
        reachable = (continuous[key].hull(endpoint[key]) + padding).intersect(invariant)
        tube[key] = reachable.hull(grid[key]).hull(new[key])
    enclosed = model.environment(inputs, tube, guards=True)
    return new, endpoint, tube, enclosed, {
        "iterations": 1, "inclusion_passes": 0, "contraction_upper": None,
        "stability": dict(trial["stability"]), "selection": selection["identity"],
        "endpoint_error_si": wire(radius), "grid_horizon_error_si": candidate["endpoint_error_si"],
        "nonnegative_invariant": positive, "direct_linear_residual_si": "0/1" if scheme == "backward_euler" else None,
    }
