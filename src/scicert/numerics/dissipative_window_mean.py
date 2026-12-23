"""Bound means of dissipative coupled states around an exact affine reference path."""
from fractions import Fraction

from ..core.codec import canonical
from ..core.errors import require
from . import continuous_forward as forward, coupled_history as flow


LAW_FORMATS = (flow.DISSIPATIVE_FORMAT, flow.TREND_FORMAT)


def read_intervention(value, budget):
    fields = {"state", "start", "forcing_multiplier"}
    if type(value) is dict and "stop" in value:
        fields.add("stop")
    forward._fields(value, fields, "FINITE_WORLD_FIELDS")
    require(forward._label(value["state"]), "DISSIPATIVE_INTERVENTION_STATE")
    start = forward._number(value["start"], budget)
    gain = forward._number(value["forcing_multiplier"], budget)
    stop = forward._number(value["stop"], budget) if "stop" in value else None
    require(stop is None or start < stop, "DISSIPATIVE_INTERVENTION_TIME")
    return start, gain, stop


def _equilibrium(matrix, forcing, axes, budget):
    """Solve for the constant and every nuisance coefficient in one rational elimination."""
    size = len(matrix)
    require(size * (size + 1 + len(axes)) <= budget.limits.nodes, "RESOURCE_LIMIT",
            "Augmented equilibrium system exceeds the matrix size budget")
    rows = []
    for coefficients, source in zip(matrix, forcing, strict=True):
        budget.tick()
        row = dict(coefficients)
        row.update({size + col: -q for col, q in source.items()})
        rows.append(row)
    for col in range(size):
        budget.tick(size)
        pivot_index = next((i for i in range(col, size) if rows[i].get(col)), None)
        require(pivot_index is not None, "UNRESOLVED_OBLIGATION", "A unique affine equilibrium could not be established")
        rows[col], rows[pivot_index] = rows[pivot_index], rows[col]
        divisor = rows[col][col]
        pivot = {j: budget.fraction(q / divisor) for j, q in rows[col].items()}
        rows[col] = pivot
        for i, row in enumerate(rows):
            if i != col and col in row:
                rows[i] = flow._add_scaled(row, pivot, -row[col], budget)
    return [{j - size: q for j, q in row.items() if j >= size} for row in rows]


def _physical_trend(size, initial, matrix, forcing, scales, budget):
    # The extra solver coordinates accumulate the forcing. Damping applies to
    # the physical block of the deviation from a moving particular solution.
    physical = [{j: q for j, q in row.items() if j < size} for row in matrix[:size]]
    scales = scales[:size]
    margins = []
    for i, row in enumerate(physical):
        off_diagonal = flow.ZERO
        for j, q in row.items():
            if j != i:
                off_diagonal = budget.fraction(off_diagonal + budget.fraction(abs(q) * scales[j]))
        margins.append(budget.fraction(-row.get(i, flow.ZERO) - budget.fraction(off_diagonal / scales[i])))
    return initial[:size], physical, forcing[:size], forcing[size:], scales, min(margins)


def _damping_factors(margin, age, duration, budget):
    spin_denominator = budget.fraction(flow.ONE + budget.fraction(margin * age))
    spin_up = budget.fraction(flow.ONE / spin_denominator)
    averaging = min(flow.ONE, budget.fraction(flow.ONE / budget.fraction(margin * duration)))
    return spin_up, averaging


def reduce_law(law, bounds, state, window, budget, *, include_net_rate=False, intervention=None):
    """Enclose the mean of the original trajectory over the registered window."""
    require(type(law) is dict and law.get("format") in LAW_FORMATS,
            "UNSUPPORTED_DISSIPATIVE_WINDOW_LAW")
    require(type(bounds) is dict and len(bounds) <= 64 and all(forward._label(k) for k in bounds),
            "COUPLED_HISTORY_AXES")
    axes = sorted(bounds)
    box = []
    for name in axes:
        band = bounds[name]
        require(type(band) in (tuple, list) and len(band) == 2 and all(type(q) in (Fraction, int) for q in band)
                and band[0] <= band[1], "COUPLED_HISTORY_AXIS_BOUNDS")
        box.append(tuple(budget.fraction(Fraction(v)) for v in band))
    start, end, datum, states, kinds, scales, initial, matrix, forcing, _, margin = flow._read(law, axes, budget)
    trending = law["format"] == flow.TREND_FORMAT
    if trending:
        initial, matrix, forcing, trend, scales, margin = _physical_trend(
            len(kinds), initial, matrix, forcing, scales, budget)
        states = states[:len(kinds)]
    require(forward._label(state) and state in states, "DISSIPATIVE_WINDOW_STATE")
    forward._fields(window, ("lower", "upper", "time_unit", "time_datum"), "DISSIPATIVE_WINDOW_FIELDS")
    require(window["time_unit"] == "s" and window["time_datum"] == datum, "DISSIPATIVE_WINDOW_CLOCK")
    lo, hi = (forward._number(window[k], budget) for k in ("lower", "upper"))
    require(start <= lo < hi <= end, "DISSIPATIVE_WINDOW_HORIZON")
    require(margin > 0, "UNRESOLVED_OBLIGATION",
            "The registered generator must have a strictly positive scaled diagonal dissipation margin")

    intervention_equilibrium = None
    if intervention is not None:
        switch, gain, stop = read_intervention(intervention, budget)
        source_name = intervention["state"]
        require(source_name in states, "DISSIPATIVE_INTERVENTION_STATE")
        require(start <= switch <= lo and (stop is None or stop <= end), "DISSIPATIVE_INTERVENTION_TIME")
        source = states.index(source_name)
        difference = budget.fraction(gain - flow.ONE)
        changed = [{} for _ in states]
        changed[source] = flow._add_scaled({}, forcing[source], difference, budget)
        intervention_equilibrium = _equilibrium(matrix, changed, axes, budget)

    velocities = None
    if trending:
        velocities = _equilibrium(matrix, trend, axes, budget)
        forcing = [flow._add_scaled(row, velocity, -flow.ONE, budget)
                   for row, velocity in zip(forcing, velocities, strict=True)]
    reference_initial = _equilibrium(matrix, forcing, axes, budget)
    radius = flow.ZERO
    for start_row, reference, scale in zip(initial, reference_initial, scales, strict=True):
        displacement = flow._add_scaled(start_row, reference, -flow.ONE, budget)
        left, right = flow._range(displacement, box, budget)
        radius = max(radius, budget.fraction(max(abs(left), abs(right)) / scale))

    age = budget.fraction(lo - start)
    duration = budget.fraction(hi - lo)
    spin_up, averaging = _damping_factors(margin, age, duration, budget)
    selected = states.index(state)
    initial_error = budget.fraction(scales[selected] * radius)
    error = budget.fraction(budget.fraction(initial_error * spin_up) * averaging)
    center = reference_initial[selected]
    if velocities is not None:
        midpoint = budget.fraction(age + budget.fraction(duration / 2))
        center = flow._add_scaled(center, velocities[selected], midpoint, budget)
    lower, upper = flow._range(center, box, budget)

    number_chars = 0

    def wire(q):
        nonlocal number_chars
        budget.tick()
        text = flow._wire(q, budget)
        number_chars += len(text)
        require(number_chars <= budget.limits.bytes, "BYTE_LIMIT", "Dissipative equilibrium report")
        return text

    def form(row):
        return {"affine_constant": wire(row.get(0, flow.ZERO)),
                "affine_coefficients": {axis: wire(row.get(j, flow.ZERO)) for j, axis in enumerate(axes, 1)}}

    references = {name: form(row) for name, row in zip(states, reference_initial, strict=True)}
    report = {
        "dynamics_format": law["format"], "state": state, "support": law["supports"][state], "unit": law["states"][state],
        "time_datum": datum, "time_unit": "s", "horizon": [wire(start), wire(end)], "window": [wire(lo), wire(hi)],
        **flow._state_trace(states, scales, budget),
        "nuisance_bounds": {name: [wire(a), wire(b)] for name, (a, b) in zip(axes, box, strict=True)},
        "weighted_dissipation_margin": wire(margin), "initial_scaled_distance_bound": wire(radius),
        "spin_up_factor": wire(spin_up), "time_averaging_factor": wire(averaging),
        "transient_error": wire(error), "solver_error": wire(flow.ZERO),
        "mean_box_enclosure": [wire(budget.fraction(lower - error)), wire(budget.fraction(upper + error))],
    }
    if velocities is None:
        report.update(equilibrium=references, equilibrium_box_range=[wire(lower), wire(upper)])
    else:
        report.update(reference_initial=references,
                      reference_velocity={name: form(row) for name, row in zip(states, velocities, strict=True)},
                      window_reference=form(center), window_reference_box_range=[wire(lower), wire(upper)])
    if include_net_rate:
        finish_age = budget.fraction(hi - start)
        finish_denominator = budget.fraction(flow.ONE + budget.fraction(margin * finish_age))
        finish_factor = budget.fraction(flow.ONE / finish_denominator)
        endpoint_factors = budget.fraction(spin_up + finish_factor)
        rate_error = budget.fraction(budget.fraction(initial_error * endpoint_factors) / duration)
        report["net_rate"] = {"reference": form({} if velocities is None else velocities[selected]),
                              "transient_error": wire(rate_error)}
    if intervention_equilibrium is not None:
        # Both trajectories start with the same state at the switch.
        displacement = flow.ZERO
        for equilibrium, scale in zip(intervention_equilibrium, scales, strict=True):
            left, right = flow._range(equilibrium, box, budget)
            displacement = max(displacement, budget.fraction(max(abs(left), abs(right)) / scale))
        spin, average = _damping_factors(margin, budget.fraction(lo - switch), duration, budget)
        initial_error = budget.fraction(scales[selected] * displacement)
        error = budget.fraction(budget.fraction(initial_error * spin) * average)
        effect = {"equilibrium": {name: form(eq) for name, eq in zip(states, intervention_equilibrium, strict=True)}}
        if stop is not None:
            reference = intervention_equilibrium[selected]
            if stop < hi:
                late_lower = max(lo, stop)
                late_duration = budget.fraction(hi - late_lower)
                weight = budget.fraction(late_duration / duration)
                late_spin, late_average = _damping_factors(margin, budget.fraction(late_lower - stop), late_duration, budget)
                late_error = budget.fraction(budget.fraction(initial_error * late_spin) * late_average)
                error = budget.fraction(error + budget.fraction(weight * late_error))
                reference = flow._add_scaled({}, reference, budget.fraction(flow.ONE - weight), budget)
            effect["reference"] = form(reference)
        effect["transient_error"] = wire(error)
        report["forcing_intervention"] = effect
    canonical(report, budget.limits)
    return report
