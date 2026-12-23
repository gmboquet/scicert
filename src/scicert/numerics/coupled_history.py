"""Enclose coupled ODE histories and read them at shared affine nuisance-dependent ages."""
from dataclasses import dataclass
from decimal import Decimal
from fractions import Fraction
import re

from ..core.codec import canonical
from ..core.errors import require
from ..core.measures import unit
from ..core.scientific_objects import TIME_DIMENSION
from ..core.types import unit_type
from . import affine_forward as affine, continuous_forward as forward


FORMAT = "scicert-coupled-affine-ode/1"
DISSIPATIVE_FORMAT = "scicert-coupled-affine-ode/2"
TREND_FORMAT = "scicert-coupled-affine-ode/3"
NONEXPANSIVE_FORMAT = "scicert-coupled-affine-ode/4"
BILINEAR_FORMAT = "scicert-coupled-bilinear-ode/1"
FORMATS = (FORMAT, DISSIPATIVE_FORMAT, TREND_FORMAT, BILINEAR_FORMAT, NONEXPANSIVE_FORMAT)
DISSIPATIVE_ERROR_CONTROL = "scaled-diagonal-dissipation/v1"
NONEXPANSIVE_ERROR_CONTROL = "scaled-diagonal-nonexpansion/v1"
FORCING_TREND_MODEL = "affine-in-elapsed-seconds/v1"
INTERACTION_MODEL = "autonomous-driver-product/v1"
PRODUCT_STATE = "@product"
ZERO = Fraction(0)
ONE = Fraction(1)


def _wire(q, budget):
    limit = budget.limits.string_chars
    require(max(q.numerator.bit_length(), q.denominator.bit_length()) <= 4 * limit, "STRING_LIMIT")
    value = f"{Decimal(q.numerator):f}/{Decimal(q.denominator):f}"
    require(len(value) <= limit, "STRING_LIMIT")
    return value


def _add_scaled(row, term, weight, budget):
    """Return row + weight*term without mutating either original affine form."""
    if not weight or not term:
        return row
    result = dict(row)
    for j, q in term.items():
        value = budget.fraction(result.get(j, ZERO) + budget.fraction(weight * q))
        if value:
            result[j] = value
        else:
            result.pop(j, None)
    return result


def _range(row, box, budget):
    lo = hi = row.get(0, ZERO)
    for j, q in row.items():
        if j:
            a, b = box[j - 1]
            low, high = (a, b) if q > 0 else (b, a)
            lo = budget.fraction(lo + budget.fraction(q * low))
            hi = budget.fraction(hi + budget.fraction(q * high))
    return lo, hi


def _value(row, point, budget):
    total = row.get(0, ZERO)
    for j, q in row.items():
        if j:
            total = budget.fraction(total + budget.fraction(q * point[j - 1]))
    return total


def _form(doc, bounds, budget):
    base, coefficients = forward._form(doc, bounds, budget)
    return {i: q for i, q in enumerate((base, *coefficients)) if q}


@dataclass(frozen=True)
class _ProductLift:
    left: int
    right: int
    scale: Fraction
    terms: dict

    def extend(self, initial, generator, forcing, scales, budget):
        """Append the affine initial product and its exact product-rule equation."""
        i, j = self.left, self.right
        for k in (i, j):
            require(generator[k].keys() <= {k} and forcing[k].keys() <= {0},
                    "COUPLED_HISTORY_INTERACTION_DRIVER")
        constant, variable = i, j
        if initial[i].keys() - {0}:
            constant, variable = j, i
        require(initial[constant].keys() <= {0}, "COUPLED_HISTORY_INTERACTION_INITIAL")
        initial.append(_add_scaled({}, initial[variable], initial[constant].get(0, ZERO), budget))

        # For U' = aU + u and V' = dV + v, P = UV satisfies P' = vU + uV + (a+d)P.
        diagonal = budget.fraction(generator[i].get(i, ZERO) + generator[j].get(j, ZERO))
        row = {i: forcing[j].get(0, ZERO), j: forcing[i].get(0, ZERO), len(scales): diagonal}
        row = {k: value for k, value in row.items() if value}
        generator.append(row)
        forcing.append({})
        scales.append(self.scale)
        norm = ZERO
        for k, coefficient in row.items():
            norm = budget.fraction(norm + budget.fraction(abs(coefficient) * scales[k]))
        return budget.fraction(norm / self.scale)


def _read_product(law, index, kinds, scales, budget):
    spec = law["interaction"]
    forward._fields(spec, ("left", "right", "terms"), "COUPLED_HISTORY_INTERACTION")
    left, right, terms = spec["left"], spec["right"], spec["terms"]
    require(PRODUCT_STATE not in index and forward._label(left) and forward._label(right)
            and left in index and right in index and left != right, "COUPLED_HISTORY_INTERACTION_DRIVER")
    require(type(terms) is dict and terms and terms.keys() <= index.keys() and terms.keys().isdisjoint((left, right)),
            "COUPLED_HISTORY_INTERACTION_TARGET")
    support = law["supports"][left]
    require(law["supports"][right] == support and all(law["supports"][k] == support for k in terms),
            "COUPLED_HISTORY_INTERACTION_SUPPORT")
    product_dim = unit_type([a + b for a, b in zip(kinds[left][1], kinds[right][1], strict=True)])
    coefficients = {}
    for target, term in terms.items():
        forward._fields(term, ("coefficient", "dimension"), "COUPLED_HISTORY_INTERACTION_TERM")
        expected = tuple(d - p - t for d, p, t in
                         zip(kinds[target][1], product_dim, TIME_DIMENSION.exponents, strict=True))
        require(unit_type(term["dimension"]) == expected, "COUPLED_HISTORY_INTERACTION_DIMENSION")
        coefficient = forward._number(term["coefficient"], budget)
        require(coefficient != 0, "COUPLED_HISTORY_INTERACTION_COEFFICIENT")
        coefficients[target] = coefficient
    i, j = index[left], index[right]
    return _ProductLift(i, j, budget.fraction(scales[i] * scales[j]), coefficients)


def _read(law, axes, budget):
    fields = {"format", "states", "supports", "time_unit", "time_datum", "start", "end",
              "scales", "initial", "generator", "forcing"}
    signed_margin = type(law) is dict and law.get("format") in (DISSIPATIVE_FORMAT, NONEXPANSIVE_FORMAT)
    trending = type(law) is dict and law.get("format") == TREND_FORMAT
    bilinear = type(law) is dict and law.get("format") == BILINEAR_FORMAT
    if signed_margin:
        fields.add("error_control")
    if trending:
        fields.add("forcing_trend")
    if bilinear:
        fields.add("interaction")
    forward._fields(law, fields, "COUPLED_HISTORY_FIELDS")
    if signed_margin:
        control = DISSIPATIVE_ERROR_CONTROL if law["format"] == DISSIPATIVE_FORMAT else NONEXPANSIVE_ERROR_CONTROL
        require(law["error_control"] == control, "UNSUPPORTED_COUPLED_HISTORY_ERROR_CONTROL")
    datum = law["time_datum"]
    require(law["format"] in FORMATS and law["time_unit"] == "s"
            and type(datum) is str and re.fullmatch(r"sha256:[0-9a-f]{64}", datum), "COUPLED_HISTORY_CLOCK")
    a, b = (forward._number(law[k], budget) for k in ("start", "end"))
    require(a < b, "COUPLED_HISTORY_HORIZON")
    charts = law["states"]
    require(type(charts) is dict and 1 <= len(charts) <= 64 and all(forward._label(n) for n in charts),
            "COUPLED_HISTORY_STATES")
    states = sorted(charts)
    for field in ("supports", "scales", "initial", "generator", "forcing"):
        forward._fields(law[field], states, "COUPLED_HISTORY_STATE_ROSTER")
    if trending:
        forward._fields(law["forcing_trend"], states, "COUPLED_HISTORY_STATE_ROSTER")
        budget.tick(len(states))
        auxiliary_names = [f"@forcing/{name}" for name in states]
        require(charts.keys().isdisjoint(auxiliary_names), "COUPLED_HISTORY_STATE_ROSTER")
    require(all(forward._label(s) for s in law["supports"].values()), "COUPLED_HISTORY_SUPPORT")
    kinds, scales = {}, []
    for name in states:
        kind, scale, offset = unit(charts[name], budget)
        require(kind[0] == "difference" and scale == 1 and offset == 0, "COUPLED_HISTORY_STATE_CHART")
        kinds[name] = kind
        scale = forward._number(law["scales"][name], budget)
        require(scale > 0, "COUPLED_HISTORY_STATE_SCALE")
        scales.append(scale)
    time_dim = TIME_DIMENSION.exponents
    index = {name: i for i, name in enumerate(states)}
    product = _read_product(law, index, kinds, scales, budget) if bilinear else None
    generator, forcing_docs, lipschitz = [], {}, ZERO
    dissipation_margin = None
    if trending:
        duration = budget.fraction(b - a)
        auxiliary_scales = [budget.fraction(scale / duration) for scale in scales]
        trend_docs = {}
    for i, dest in enumerate(states):
        entries = law["generator"][dest]
        require(type(entries) is dict and entries.keys() <= charts.keys(), "COUPLED_HISTORY_GENERATOR")
        dst_dim = kinds[dest][1]
        row = {}
        norm = ZERO
        for src, entry in sorted(entries.items()):
            forward._fields(entry, ("value", "dimension"), "COUPLED_HISTORY_GENERATOR")
            expected = tuple(d - s - t for d, s, t in zip(dst_dim, kinds[src][1], time_dim, strict=True))
            require(unit_type(entry["dimension"]) == expected, "COUPLED_HISTORY_GENERATOR_DIMENSION")
            q = forward._number(entry["value"], budget)
            if q:
                j = index[src]
                row[j] = q
                norm = budget.fraction(norm + budget.fraction(abs(q) * scales[j]))
        if trending:
            row[len(states) + i] = ONE
            norm = budget.fraction(norm + auxiliary_scales[i])
        if product is not None and dest in product.terms:
            weight = product.terms[dest]
            row[len(states)] = weight
            norm = budget.fraction(norm + budget.fraction(abs(weight) * product.scale))
        generator.append(row)
        row_norm = budget.fraction(norm / scales[i])
        lipschitz = max(lipschitz, row_norm)
        if signed_margin:
            diagonal = row.get(i, ZERO)
            # On the diagonal the ratio of the source and destination scales is one.
            off_diagonal = budget.fraction(row_norm - abs(diagonal))
            margin = budget.fraction(-diagonal - off_diagonal)
            dissipation_margin = margin if dissipation_margin is None else min(dissipation_margin, margin)
        source = law["forcing"][dest]
        forward._fields(source, ("dimension", "form"), "COUPLED_HISTORY_FORCING")
        require(unit_type(source["dimension"]) == tuple(d - t for d, t in zip(dst_dim, time_dim, strict=True)),
                "COUPLED_HISTORY_FORCING_DIMENSION")
        forcing_docs[dest] = source["form"]
        if trending:
            trend = law["forcing_trend"][dest]
            forward._fields(trend, ("dimension", "form"), "COUPLED_HISTORY_FORCING_TREND")
            expected = tuple(d - 2 * t for d, t in zip(dst_dim, time_dim, strict=True))
            require(unit_type(trend["dimension"]) == expected, "COUPLED_HISTORY_FORCING_TREND_DIMENSION")
            trend_docs[dest] = trend["form"]
    initial = affine._forms(law["initial"], states, axes, budget)
    forcing = affine._forms(forcing_docs, states, axes, budget)
    if trending:
        # H_i starts at zero and H'_i = g_i(z), giving H_i = (t - start) * g_i(z).
        # The physical equation uses H_i with coefficient one. Both sweeps use this same lifted system.
        forcing.extend(affine._forms(trend_docs, states, axes, budget))
        initial.extend({} for _ in states)
        generator.extend({} for _ in states)
        scales.extend(auxiliary_scales)
        states.extend(auxiliary_names)
    if product is not None:
        lipschitz = max(lipschitz, product.extend(initial, generator, forcing, scales, budget))
        states.append(PRODUCT_STATE)
    return a, b, datum, states, kinds, scales, initial, generator, forcing, lipschitz, dissipation_margin


@dataclass
class _Probe:
    state: str
    index: int
    age: dict
    calibration: dict
    structural: Fraction
    lo: Fraction
    mid: Fraction
    hi: Fraction
    first: int
    middle: int
    last: int
    at_mid: dict | None = None
    slope: Fraction = ZERO
    solver: Fraction = ZERO
    chronology: Fraction = ZERO


def _probes(law, bounds, box, probes, observed_ages, states, start, end, h, steps, budget):
    require(type(probes) is dict and probes and all(k is None or forward._label(k) for k in probes)
            and type(observed_ages) is dict and probes.keys() - {None} <= observed_ages.keys(),
            "COUPLED_HISTORY_PROBE_ROSTER")

    def stage(t):
        return min(steps - 1, (budget.fraction(t - start) // h))

    result = {}
    for label, p in probes.items():
        fields = {"state", "support", "time_datum", "age", "structural_error"}
        forward._fields(p, fields if label is None else fields | {"calibration"}, "COUPLED_HISTORY_PROBE")
        state = p["state"]
        require(forward._label(state) and state in law["states"] and p["support"] == law["supports"][state]
                and p["time_datum"] == law["time_datum"], "COUPLED_HISTORY_PROBE_BINDING")
        age = _form(p["age"], bounds, budget)
        lo, hi = _range(age, box, budget)
        require(start <= lo <= hi <= end, "COUPLED_HISTORY_PROBE_TIME")
        if label is not None:
            observed = observed_ages[label]
            require(type(observed) in (tuple, list) and len(observed) == 2
                    and all(type(q) in (int, Fraction) for q in observed)
                    and observed[0] <= lo <= hi <= observed[1], "COUPLED_HISTORY_READING_AGE")
        calibration = {} if label is None else _form(p["calibration"], bounds, budget)
        structural = forward._number(p["structural_error"], budget)
        require(structural >= 0, "COUPLED_HISTORY_STRUCTURAL_ERROR")
        mid = budget.fraction(budget.fraction(lo + hi) / 2)
        result[label] = _Probe(state, states.index(state), age, calibration, structural, lo, mid, hi,
                               stage(lo), stage(mid), stage(hi))
    return result


def _advance(u, d, h, budget):
    return [_add_scaled(row, slope, h, budget) for row, slope in zip(u, d, strict=True)]


def _error(e, k, dt, lipschitz, budget, dissipation_margin=None):
    if dissipation_margin is not None and dissipation_margin > 0:
        return max(e, budget.fraction(budget.fraction(dt * k) / dissipation_margin))
    numerator = budget.fraction(e + budget.fraction(budget.fraction(budget.fraction(dt * dt) * k) / 2))
    if dissipation_margin == 0:
        # The flow is nonexpansive. Integrate the residual bound u*K over this partial or full step.
        return numerator
    return budget.fraction(numerator / budget.fraction(ONE - budget.fraction(dt * lipschitz)))


def _state_trace(states, scales, budget):
    return {"state_order": states,
            "state_scales": {state: _wire(s, budget) for state, s in zip(states, scales, strict=True)}}


def _chronology(probes, initial, matrix, forcing, start, h, box, budget):
    # A second nominal sweep supplies only the clipped knot values needed by probes that cross stages.
    # The affine reference at each probe's midpoint is already known. Memory is independent of mesh length.
    starts, ends = {}, {}
    for label, p in probes.items():
        if p.first != p.last and p.lo != p.hi:
            starts.setdefault(p.first, []).append(label)
            ends.setdefault(p.last, []).append(label)
    if not starts:
        return
    active, u, t = {}, initial, start
    for k in range(max(ends) + 1):
        budget.tick()
        next_t = budget.fraction(t + h)
        d = affine._product(matrix, u, budget, increment=forcing)
        for label in starts.get(k, ()):
            active[label] = probes[label]
        for p in active.values():
            # At fixed z the discrepancy is affine in t on this segment. Take the exact box extrema at its ends.
            a, b = max(t, p.lo), min(next_t, p.hi)
            for at in ((a,) if a == b else (a, b)):
                row = _add_scaled(u[p.index], d[p.index], budget.fraction(at - t), budget)
                delta = _add_scaled(row, p.at_mid, -ONE, budget)
                intercept = budget.fraction(-p.slope * budget.fraction(at - p.mid))
                delta = _add_scaled(delta, {0: intercept}, ONE, budget)
                lower, upper = _range(delta, box, budget)
                p.chronology = max(p.chronology, abs(lower), abs(upper))
        for label in ends.get(k, ()):
            del active[label]
        u = _advance(u, d, h, budget)
        t = next_t


def _mean_wire(total, error_sum, scale, denominator, axes, budget):
    mean_error = budget.fraction(budget.fraction(scale / denominator) * error_sum)
    return {
        "affine_constant": _wire(budget.fraction(total.get(0, ZERO) / denominator), budget),
        "affine_coefficients": {name: _wire(budget.fraction(total.get(j, ZERO) / denominator), budget)
                                for j, name in enumerate(axes, start=1)},
        "solver_error": _wire(mean_error, budget),
    }


def evaluate(law, bounds, probes, observed_ages, budget, *, steps, target_mean=None, mean_window=None, target_segments=None):
    """Return shared affine probe responses and an exact-rational mesh/error trace.

    The canonical state error is bounded by its positive state scale times the
    global weighted error. The one-step residual bound also applies to every
    partial step. Probe reduction uncertainty combines this numerical bound
    with the error of the affine approximation to the variable-age Euler path.
    """
    require(type(steps) is int and 1 <= steps <= 4096, "COUPLED_HISTORY_STEPS")
    require(type(bounds) is dict and len(bounds) <= 64 and all(forward._label(n) for n in bounds),
            "COUPLED_HISTORY_AXES")
    box = tuple(bounds.values())
    for pair in box:
        require(type(pair) in (list, tuple) and len(pair) == 2
                and all(type(q) in (int, Fraction) for q in pair) and pair[0] <= pair[1], "COUPLED_HISTORY_AXIS_BOUNDS")
    # Convert integer endpoints before midpoint divisions to keep all state and clock arithmetic rational.
    box = tuple(tuple(budget.fraction(Fraction(v)) for v in pair) for pair in box)
    axes = tuple(bounds)
    start, end, _, states, kinds, scales, initial, matrix, forcing, lipschitz, margin = _read(law, axes, budget)
    h = budget.fraction(budget.fraction(end - start) / steps)
    readers = _probes(law, bounds, box, probes, observed_ages, states, start, end, h, steps, budget)
    if margin is None:
        require(budget.fraction(h * lipschitz) < 1, "UNRESOLVED_OBLIGATION",
                "The registered Euler step times the scaled generator norm must be less than one")
    elif law["format"] == NONEXPANSIVE_FORMAT:
        require(margin >= 0, "UNRESOLVED_OBLIGATION",
                "The registered generator must have a nonnegative scaled diagonal dissipation margin")
    else:
        require(margin > 0, "UNRESOLVED_OBLIGATION",
                "The registered generator must have a strictly positive scaled diagonal dissipation margin")
    center = tuple(budget.fraction(budget.fraction(a + b) / 2) for a, b in box)
    midpoints, uppers = {}, {}
    for p in readers.values():
        midpoints.setdefault(p.middle, []).append(p)
        uppers.setdefault(p.last, []).append(p)
    mesh, byte_count, state_nodes = [], 0, 0
    state_trace = None
    if law["format"] in (TREND_FORMAT, BILINEAR_FORMAT):
        state_trace = _state_trace(states, scales, budget)
        if law["format"] == TREND_FORMAT:
            state_trace.update(forcing_trend_model=FORCING_TREND_MODEL, physical_state_order=states[:len(kinds)])
        else:
            interaction = law["interaction"]
            state_trace.update(interaction_model=INTERACTION_MODEL, physical_state_order=states[:len(kinds)],
                               interaction_drivers=[interaction["left"], interaction["right"]])
            state_nodes += 2
        byte_count = len(canonical(state_trace, budget.limits))
        # Count names in both lists and the keys and values of the enlarged scale map.
        state_nodes += 1 + 2 * len(state_trace) + 3 * len(states) + len(kinds)
    u, t, e = initial, start, ZERO
    maximum_defect = ZERO
    mean_sums = {}
    if law["format"] == BILINEAR_FORMAT:
        mean_sums[len(states) - 1] = {}  # The lifted driver product.
    if target_mean is not None:
        require(None in readers, "COUPLED_HISTORY_TARGET_MEAN_PROBE")
    if target_segments is not None:
        segment_lo, segment_hi, emit = target_segments
        require(None in readers and start <= segment_lo < segment_hi <= end, "COUPLED_THRESHOLD_WINDOW")
        segment_index = readers[None].index
    if mean_window is not None:
        require(target_mean is not None and type(mean_window) is tuple and len(mean_window) == 2
                and all(type(v) in (Fraction, int) for v in mean_window), "COUPLED_HORIZON_MEAN_WINDOW")
        window_lo, window_hi = (budget.fraction(Fraction(v)) for v in mean_window)
        require(start <= window_lo < window_hi <= end, "COUPLED_HORIZON_MEAN_WINDOW")
        if window_lo == start and window_hi == end:
            mean_window = None
        else:
            target_index = readers[None].index
            window_sum, window_error = {}, ZERO
    if None in readers and ((target_mean is not None and mean_window is None) or law["format"] == NONEXPANSIVE_FORMAT):
        mean_sums[readers[None].index] = {}
    if mean_sums:
        half_step = budget.fraction(h / 2)
        error_sum = ZERO
    for k in range(steps):
        budget.tick()
        next_t = budget.fraction(t + h)
        d = affine._product(matrix, u, budget, increment=forcing)
        ad = affine._product(matrix, d, budget)
        defect = ZERO
        for row, scale in zip(ad, scales, strict=True):
            a, b = _range(row, box, budget)
            defect = max(defect, budget.fraction(max(abs(a), abs(b)) / scale))
        if margin is not None:
            maximum_defect = max(maximum_defect, defect)
        next_e = _error(e, defect, h, lipschitz, budget, margin)
        if mean_sums:
            # The linear Euler segment's midpoint is its time average for each shared nuisance assignment.
            for i, total in mean_sums.items():
                midpoint = _add_scaled(u[i], d[i], half_step, budget)
                mean_sums[i] = _add_scaled(total, midpoint, ONE, budget)
            error_sum = budget.fraction(error_sum + next_e)
        if mean_window is not None and window_lo < next_t and t < window_hi:
            left, right = max(t, window_lo), min(next_t, window_hi)
            duration = budget.fraction(right - left)
            midpoint = budget.fraction(budget.fraction(left - t) + budget.fraction(duration / 2))
            segment_mean = _add_scaled(u[target_index], d[target_index], midpoint, budget)
            window_sum = _add_scaled(window_sum, segment_mean, duration, budget)
            # The full-step radius bounds the continuous state throughout this overlap.
            window_error = budget.fraction(window_error + budget.fraction(duration * next_e))
        record = {"start": _wire(t, budget), "end": _wire(next_t, budget), "defect_slope_bound": _wire(defect, budget),
                  "scaled_error_start": _wire(e, budget), "scaled_error_end": _wire(next_e, budget)}
        byte_count += len(canonical(record, budget.limits)) + 1
        require(byte_count <= budget.limits.bytes and state_nodes + 11 * (len(mesh) + 1) <= budget.limits.nodes,
                "RESOURCE_LIMIT", "Coupled ODE mesh trace")
        mesh.append(record)
        for p in midpoints.get(k, ()):
            p.at_mid = _add_scaled(u[p.index], d[p.index], budget.fraction(p.mid - t), budget)
            p.slope = _value(d[p.index], center, budget)
            if p.first == p.last and p.lo != p.hi:
                a, b = _range(d[p.index], box, budget)
                deviation = max(abs(budget.fraction(a - p.slope)), abs(budget.fraction(b - p.slope)))
                p.chronology = budget.fraction(budget.fraction(p.hi - p.mid) * deviation)
        for p in uppers.get(k, ()):
            partial = _error(e, defect, budget.fraction(p.hi - t), lipschitz, budget, margin)
            p.solver = budget.fraction(scales[p.index] * partial)
        next_u = _advance(u, d, h, budget)
        if target_segments is not None and segment_lo < next_t and t < segment_hi:
            left, right = max(t, segment_lo), min(next_t, segment_hi)
            first = u[segment_index] if left == t else _add_scaled(
                u[segment_index], d[segment_index], budget.fraction(left - t), budget)
            last = next_u[segment_index] if right == next_t else _add_scaled(
                u[segment_index], d[segment_index], budget.fraction(right - t), budget)
            emit(k, left, right, first, last, budget.fraction(scales[segment_index] * next_e))
        u = next_u
        t, e = next_t, next_e

    _chronology(readers, initial, matrix, forcing, start, h, box, budget)
    trace = {"steps": steps, "start": _wire(start, budget), "end": _wire(end, budget), "step_size": _wire(h, budget),
             "nuisance_axes": list(axes), **(state_trace or _state_trace(states, scales, budget)),
             "weighted_lipschitz": _wire(lipschitz, budget), "mesh": mesh, "target": None, "channels": {}}
    for i, midpoint_sum in mean_sums.items():
        # Each full-step error covers all intermediate times. The mesh has equal step durations.
        mean = _mean_wire(midpoint_sum, error_sum, scales[i], steps, axes, budget)
        if law["format"] == BILINEAR_FORMAT and i == len(states) - 1:
            trace["mean_driver_product"] = mean
        else:
            state_mean = {"state": states[i], **mean}
            if target_mean is not None and mean_window is None:
                target_mean.update(state_mean)
            if law["format"] == NONEXPANSIVE_FORMAT:
                trace["target_state_time_mean"] = state_mean
                byte_count += len(canonical(state_mean, budget.limits))
                require(byte_count <= budget.limits.bytes, "BYTE_LIMIT", "Coupled ODE mesh and target state time mean")
    if mean_window is not None:
        duration = budget.fraction(window_hi - window_lo)
        target_mean.update(state=states[target_index],
                           **_mean_wire(window_sum, window_error, scales[target_index], duration, axes, budget))
    if margin is not None:
        # Each step increases or preserves the bound, including the accumulated zero-margin residual.
        uniform_bound = e
        duration = budget.fraction(end - start)
        mean_net_rates = {}
        for state, first, last, scale in zip(states, initial, u, scales, strict=True):
            # Integrating the original total RHS gives the endpoint displacement.
            # The exact initial state contributes no solver uncertainty.
            change = _add_scaled(last, first, -ONE, budget)
            error = budget.fraction(budget.fraction(scale * uniform_bound) / duration)
            rate = {"affine_constant": _wire(budget.fraction(change.get(0, ZERO) / duration), budget),
                    "affine_coefficients": {
                        name: _wire(budget.fraction(change.get(j, ZERO) / duration), budget)
                        for j, name in enumerate(axes, start=1)},
                    "solver_error": _wire(error, budget)}
            byte_count += len(canonical({state: rate}, budget.limits))
            require(byte_count <= budget.limits.bytes, "BYTE_LIMIT", "Coupled ODE mesh and mean net rates")
            mean_net_rates[state] = rate
        trace.update(error_control=law["error_control"], weighted_dissipation_margin=_wire(margin, budget),
                     maximum_defect_slope_bound=_wire(maximum_defect, budget),
                     uniform_scaled_error_bound=_wire(uniform_bound, budget), mean_net_rates=mean_net_rates)
        if law["format"] == NONEXPANSIVE_FORMAT:
            trace["finite_horizon_error_rule"] = "integrated-defect-sum/v1" if margin == 0 else "positive-margin-defect-cap/v1"
    responses = {}
    for label, p in readers.items():
        age_delta = _add_scaled(p.age, {0: p.mid}, -ONE, budget)
        form = _add_scaled(_add_scaled(p.at_mid, age_delta, p.slope, budget), p.calibration, ONE, budget)
        coefficients = tuple(form.get(i + 1, ZERO) for i in range(len(axes)))
        reduction = budget.fraction(p.solver + p.chronology)
        response = forward.Response(kinds[p.state], form.get(0, ZERO), coefficients, (p.lo, p.hi), reduction, p.structural)
        responses[label] = response
        report = {"state": p.state, "age_bounds": [_wire(p.lo, budget), _wire(p.hi, budget)],
                  "age_midpoint": _wire(p.mid, budget), "midpoint_step": p.middle, "center_slope": _wire(p.slope, budget),
                  "solver_error": _wire(p.solver, budget), "chronology_error": _wire(p.chronology, budget),
                  "reduction_error": _wire(reduction, budget), "structural_error": _wire(p.structural, budget),
                  "affine_constant": _wire(response.constant, budget),
                  "affine_coefficients": {n: _wire(v, budget) for n, v in zip(axes, coefficients, strict=True)}}
        if label is None:
            trace["target"] = report
        else:
            trace["channels"][label] = report
    canonical(trace, budget.limits)
    return responses, trace
