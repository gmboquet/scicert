"""Integrate calibrated sensor responses on one constrained uniform physical prior."""
from fractions import Fraction

from ..core.errors import require
from ..numerics import affine_polygon as polygon, closed_intervals
from . import affine_history_integrals as affine, bounded_affine_history_integrals as bounded
from . import continuous_history as history


def _form(response, dimensions):
    require(len(response.coefficients) == dimensions, "CALIBRATED_PROXY_DIMENSION")
    a = response.coefficients[0]
    b = response.coefficients[1] if dimensions == 2 else affine.ZERO
    return response.constant, a, b


def _segments(response, curve, form, domain, budget):
    """Compose the local sensor lines and bound their sensitivity on the physical support."""
    low, high = affine._extent(domain, form, budget)
    radius = budget.fraction(response.reduction_error + response.structural_error)
    left, right = budget.fraction(low - radius), budget.fraction(high + radius)
    require(curve.domain[0] <= left and right <= curve.domain[1], "UNRESOLVED_OBLIGATION",
            "Calibration domain does not cover the prior physical input enclosure")
    max_slope = affine.ZERO
    segments = []
    for (x0, y0), (x1, y1) in zip(curve.knots, curve.knots[1:]):
        budget.tick()
        # A segment merely touching an endpoint cannot amplify an error
        # confined to the admitted interval on the other side of that knot.
        if left < right and (right <= x0 or x1 <= left):
            continue
        if left == right and not x0 <= left <= x1:
            continue
        slope = budget.fraction(budget.fraction(y1 - y0) / budget.fraction(x1 - x0))
        max_slope = max(max_slope, abs(slope))
        if low == high:
            if segments or not x0 <= low <= x1:
                continue
        elif high <= x0 or x1 <= low:
            continue
        c, a, b = form
        intercept = budget.fraction(y0 + budget.fraction(slope * budget.fraction(c - x0)))
        output = (intercept, budget.fraction(slope * a), budget.fraction(slope * b))
        segments.append((x0, x1, output))
    reduction = budget.fraction(max_slope * response.reduction_error)
    structural = budget.fraction(budget.fraction(max_slope * response.structural_error) + curve.discrepancy)
    errors = {"max_abs_slope": max_slope, "reduction_error": reduction, "structural_error": structural,
              "calibration_discrepancy": curve.discrepancy}
    return segments, errors


def _cells(domain, registered, budget):
    """Stream positive-area intersections without materializing a Cartesian product."""
    outputs = {}

    def visit(vertices, index):
        budget.tick()
        if index == len(registered):
            yield vertices, outputs
            return
        name, form, segments = registered[index]
        c, a, b = form
        low, high = affine._extent(vertices, form, budget)
        for left, right, output in segments:
            budget.tick()
            if low == high:
                if not left <= low <= right:
                    continue
            elif high <= left or right <= low:
                # For a nonconstant affine input on a positive-area convex
                # parent, a single level has zero area. Strict overlap of the
                # coordinate ranges leaves a positive-area child.
                continue
            child = vertices
            if low < left:
                child = polygon.clip(child, (budget.fraction(c - left), a, b), budget)
            if right < high:
                child = polygon.clip(child, (budget.fraction(right - c), -a, -b), budget)
            outputs[name] = output
            yield from visit(child, index + 1)
            if low == high:
                # A constant input on a knot belongs to one segment for integration.
                break

    yield from visit(domain, 0)


def _triangular_cdf(t, width, budget):
    if t <= -width:
        return affine.ZERO
    if t >= width:
        return affine.ONE
    side = budget.fraction(affine.ONE - budget.fraction(abs(t) / width))
    tail = budget.fraction(budget.fraction(side * side) / 2)
    return tail if t <= 0 else budget.fraction(affine.ONE - tail)


def _future_probability_bounds(vertices, output, radius, interval, width, budget):
    lo, hi = interval
    if lo == hi:
        return history.ZERO
    a, b = affine._extent(vertices, output, budget)
    a, b = budget.fraction(a - radius), budget.fraction(b + radius)

    def probability(center):
        upper = _triangular_cdf(budget.fraction(hi - center), width, budget)
        lower = _triangular_cdf(budget.fraction(lo - center), width, budget)
        return budget.fraction(upper - lower)

    left = probability(a)
    if a == b:
        return left, left
    right = probability(b)
    midpoint = budget.fraction(budget.fraction(lo + hi) / 2)
    return min(left, right), probability(midpoint) if a < midpoint < b else max(left, right)


def _event_and_complement_mass(probability, evidence, budget):
    lo, hi = probability
    event = budget.fraction(evidence[0] * lo), budget.fraction(evidence[1] * hi)
    other = (budget.fraction(evidence[0] * budget.fraction(affine.ONE - hi)),
             budget.fraction(evidence[1] * budget.fraction(affine.ONE - lo)))
    return event, other


def _future_masses(vertices, output, radius, interval, width, evidence, budget):
    if not evidence[1]:
        return history.ZERO, evidence
    bounds = _future_probability_bounds(vertices, output, radius, interval, width, budget)
    return _event_and_complement_mass(bounds, evidence, budget)


def _joint_chance(vertices, outputs, radii, future, budget, *, unrestricted):
    """Bound the simultaneous readings conditional on any history in this cell."""
    lo = hi = affine.ONE
    for channel, interval, width in future:
        a, b = _future_probability_bounds(vertices, outputs[channel], radii[channel], interval, width, budget)
        if unrestricted:
            # The union bound on failures and each marginal success bound hold for every coupling.
            lo = max(affine.ZERO, budget.fraction(lo - budget.fraction(affine.ONE - a)))
            hi = min(hi, b)
        else:
            lo, hi = budget.fraction(lo * a), budget.fraction(hi * b)
        if not hi:
            return history.ZERO
    return lo, hi


def integrate(axes, planes, target, channels, observations, event, withheld, budget, *, age_forms=None, exact_only=False,
              future=None, integrated_future=False, joint_future=None, unrestricted_joint=False, coarsen=False, planned=False):
    """Return prior-normalized integrals on one constrained physical domain."""
    domain, area = affine._prior_domain(axes, planes, budget)
    return integrate_domains((domain,), area, len(axes), target, channels, observations, event, withheld, budget,
                             age_forms=age_forms, exact_only=exact_only, future=future, integrated_future=integrated_future,
                             joint_future=joint_future, unrestricted_joint=unrestricted_joint, coarsen=coarsen, planned=planned)


def integrate_domains(domains, prior_area, dimensions, target, channels, observations, event, withheld, budget,
                      *, age_forms=None, exact_only=False, future=None, integrated_future=False, masses_only=False,
                      joint_future=None, unrestricted_joint=False, coarsen=False, planned=False):
    """Integrate on positive-area cells with disjoint interiors under one prior density.

    The supplied area is the original physical prior's area. Restricting or
    splitting its support does not change that density. Optional age forms
    order the same physical coordinates used by every sensor. A future interval
    uses the withheld channel's original triangular width, centered at its
    calibrated physical response on the same coordinates. With integrated_future,
    each fitted likelihood piece is integrated against the pointwise predictive bounds.
    The masses_only route returns fitted, target-event, and any requested order and
    future-reading masses without computing support or first moments.
    """
    require(prior_area > 0 and channels.keys() == observations.keys() and set(withheld) <= channels.keys(),
            "CALIBRATED_PROXY_CHANNELS")
    require(not coarsen or (unrestricted_joint and joint_future is not None), "CALIBRATED_PROXY_CENSORED_READINGS")
    require(not planned or (unrestricted_joint and joint_future is not None and not coarsen), "CALIBRATED_PROXY_PLANNED_READINGS")
    target_form = _form(target, dimensions)
    target_radius = budget.fraction(target.reduction_error + target.structural_error)
    forms = {name: _form(response, dimensions) for name, (response, _) in channels.items()}
    ordering = (("age", "first"), ("age", "second")) if age_forms is not None else None
    ages = dict(zip(ordering, age_forms, strict=True)) if ordering is not None else {}
    mass_fields = ("evidence", "event", "complement")
    if not masses_only:
        mass_fields += ("moment",)
    if not masses_only or ordering is not None:
        mass_fields += ("order", "order_complement")
    if ordering is not None:
        mass_fields += ("reverse_order", "reverse_order_complement", "tie", "tie_complement")
    future_integral = None
    if future is not None:
        require(type(future) in (tuple, list) and len(future) == 2 and type(future[0]) is str and future[0] in withheld,
                "CALIBRATED_PROXY_FUTURE_CHANNEL")
        channel, interval = future
        require(type(interval) in (tuple, list) and len(interval) == 2
                and all(type(q) in (int, Fraction) for q in interval) and interval[0] <= interval[1],
                "CALIBRATED_PROXY_FUTURE_INTERVAL")
        width = observations[channel][2]
        require(type(width) in (int, Fraction) and width > 0, "CALIBRATED_PROXY_FUTURE_BANDWIDTH")
        interval = tuple(budget.fraction(Fraction(q)) for q in interval)
        width = budget.fraction(Fraction(width))
        if integrated_future:
            future_integral = channel, interval, width
        mass_fields += ("future_event", "future_complement")
    if joint_future is not None:
        names = [name for name, _ in joint_future]
        require(len(names) >= (1 if coarsen or planned else 2) and len(set(names)) == len(names) and set(names) <= set(withheld),
                "CALIBRATED_PROXY_FUTURE_CHANNEL")
        joint_future = tuple((name, interval, observations[name][2]) for name, interval in joint_future)
        require(all(width > 0 and interval[0] <= interval[1] for _, interval, width in joint_future),
                "CALIBRATED_PROXY_FUTURE_INTERVAL")
        if planned:
            mass_fields += tuple(side + "_" + field for side in ("inside", "outside") for field in ("evidence", "event", "complement"))
        elif coarsen:
            mass_fields += ("coarsened_evidence", "coarsened_event", "coarsened_complement")
        else:
            mass_fields += ("joint_future_event", "joint_future_complement")
    total = dict.fromkeys(mass_fields, history.ZERO)
    errors = {}
    if not masses_only:
        total.update(support=None, support_components=[], sensor_error_bounds=errors,
                     prediction_supports=dict.fromkeys(withheld), prediction_moments=dict.fromkeys(withheld, history.ZERO))
        prediction_components = {name: set() for name in withheld}
    counts = {"calibration_cells": 0, "lower": 0, "upper": 0}
    all_exact = True

    def add(left, right):
        return budget.fraction(left[0] + right[0]), budget.fraction(left[1] + right[1])

    for domain in domains:
        radii = {None: target_radius}
        registered = []
        for name, (response, curve) in channels.items():
            form = forms[name]
            segments, sensor = _segments(response, curve, form, domain, budget)
            radii[name] = budget.fraction(sensor["reduction_error"] + sensor["structural_error"])
            if name in errors:
                errors[name] = {k: max(v, errors[name][k]) for k, v in sensor.items()}
            else:
                errors[name] = sensor
            registered.append((name, form, segments))
        exact = not any(radii.values())
        all_exact &= exact
        require(exact or not exact_only, "UNSUPPORTED_EXACT_CALIBRATED_PROXY_POSTERIOR")
        for vertices, outputs in _cells(domain, registered, budget):
            counts["calibration_cells"] += 1
            if exact:
                row, count = affine._integrate_history(vertices, prior_area, target_form, {**outputs, **ages},
                                                       observations, event, ordering, withheld, budget, future=future_integral,
                                                       masses_only=masses_only)
                counts["lower"] += count
                counts["upper"] += count
            else:
                responses = {name: (form, radii[name]) for name, form in outputs.items()}
                responses.update({name: (form, affine.ZERO) for name, form in ages.items()})
                responses[None] = target_form, target_radius
                row, cell_counts = bounded._integrate_history(vertices, prior_area, responses, observations,
                                                              event, budget, withheld, ordering, future=future_integral,
                                                              masses_only=masses_only)
                for side, count in cell_counts.items():
                    counts[side] += count
            if future is not None and not integrated_future:
                row["future_event"], row["future_complement"] = _future_masses(
                    vertices, outputs[channel], radii[channel], interval, width, row["evidence"], budget)
            if joint_future is not None:
                chance = (_joint_chance(vertices, outputs, radii, joint_future, budget, unrestricted=unrestricted_joint)
                          if row["evidence"][1] else history.ZERO)
                if planned:
                    for field in ("evidence", "event", "complement"):
                        row["inside_" + field], row["outside_" + field] = _event_and_complement_mass(chance, row[field], budget)
                elif coarsen:
                    # The categorical observation updates both sides of the original target event.
                    for field in ("evidence", "event", "complement"):
                        lo, hi = row[field]
                        row["coarsened_" + field] = budget.fraction(lo * chance[0]), budget.fraction(hi * chance[1])
                elif chance[1]:
                    row["joint_future_event"], row["joint_future_complement"] = _event_and_complement_mass(
                        chance, row["evidence"], budget)
                else:
                    row["joint_future_event"], row["joint_future_complement"] = history.ZERO, row["evidence"]
            for name in mass_fields:
                total[name] = add(total[name], row[name])
            if masses_only:
                continue
            if row["support"] is not None:
                total["support"] = history._hull(total["support"], row["support"])
                total["support_components"].append(row["support"])
            for name in withheld:
                total["prediction_moments"][name] = add(total["prediction_moments"][name],
                                                       row["prediction_moments"][name])
                if row["prediction_supports"][name] is not None:
                    prediction_components[name].add(row["prediction_supports"][name])
                    total["prediction_supports"][name] = history._hull(total["prediction_supports"][name],
                                                                       row["prediction_supports"][name])
    if not masses_only:
        total["support_components"] = closed_intervals.union(total["support_components"])
        total["prediction_support_components"] = {k: closed_intervals.union(v) for k, v in prediction_components.items()}
    return total, counts, all_exact
