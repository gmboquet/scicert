"""Likelihood and moment bounds for affine responses with bounded discrepancies.

On the shared chronology domain each triangular density lies between two
piecewise-affine envelopes. Conditional independence of the instrument errors
is part of the fitted likelihood. Bounding the product requires no independence
of the numerical or structural discrepancies.
"""
from ..core.errors import require
from ..numerics import affine_polygon as polygon, triangular_envelopes, triangular_prediction_integrals
from . import affine_history_integrals as affine
from . import continuous_history as history


def check_profile(histories):
    """Require an affine nominal response and two nonnegative error bounds."""
    for target, outputs in histories.values():
        for response in (target, *outputs.values()):
            require(response.approximation >= 0 and response.structural >= 0
                    and all(not coefficient or sum(power) <= 1 for power, coefficient in response.terms.items()),
                    "UNSUPPORTED_BOUNDED_AFFINE_HISTORY")


def _signed_moment(vertices, factors, form, extent, positive, budget):
    """Integrate the positive or signed negative part of one affine response."""
    lo, hi = extent
    if (positive and hi <= 0) or (not positive and lo >= 0):
        return affine.ZERO
    if lo < 0 < hi:
        halfplane = form if positive else tuple(-v for v in form)
        vertices = polygon.clip(vertices, halfplane, budget)
    return polygon.integral(vertices, (*factors, form), budget)


def _precedence_mass(vertices, factors, mass, lag, extent, threshold, budget):
    """Integrate the density where lag strictly exceeds the threshold."""
    if extent[1] <= threshold:
        return affine.ZERO
    if extent[0] >= threshold:
        return mass
    # The threshold crosses the polygon and its level line has zero area.
    plane = (budget.fraction(lag[0] - threshold), lag[1], lag[2])
    return polygon.integral(polygon.clip(vertices, plane, budget), factors, budget)


def _order_masses(vertices, factors, mass, lag, radius, budget):
    """Mass where each ordering is guaranteed or possible under lag ± radius."""
    if not any(lag[1:]):
        # A threshold equality can occupy the whole polygon for a constant lag.
        low = budget.fraction(lag[0] - radius)
        high = budget.fraction(lag[0] + radius)
        return {
            "order": (mass if low > 0 else affine.ZERO, mass if high > 0 else affine.ZERO),
            "reverse_order": (mass if high < 0 else affine.ZERO, mass if low < 0 else affine.ZERO),
            "tie": (mass if low == high == 0 else affine.ZERO, mass if low <= 0 <= high else affine.ZERO),
        }

    extent = affine._extent(vertices, lag, budget)
    before = _precedence_mass(vertices, factors, mass, lag, extent, radius, budget)
    possibly_before = _precedence_mass(vertices, factors, mass, lag, extent, -radius, budget) if radius else before
    # Both threshold lines have zero area. The strip between them can tie.
    return {
        "order": (before, possibly_before),
        "reverse_order": (budget.fraction(mass - possibly_before), budget.fraction(mass - before)),
        "tie": (affine.ZERO, budget.fraction(possibly_before - before)),
    }


def _integrate_history(domain, area, responses, channels, event, budget, withheld, ordering, *,
                       future=None, masses_only=False):
    # None denotes the target, while names denote registered channels.
    predictions = () if masses_only else [None, *withheld]
    target, target_error = responses[None]
    lo, hi = event
    guaranteed = (budget.fraction(lo + target_error), budget.fraction(hi - target_error))
    possible = (budget.fraction(lo - target_error), budget.fraction(hi + target_error))
    if ordering is not None:
        (first, first_error), (second, second_error) = (responses[k] for k in ordering)
        lag = tuple(budget.fraction(b - a) for a, b in zip(first, second, strict=True))
        lag_error = budget.fraction(first_error + second_error)

    names = ("evidence", "event", "complement")
    if not masses_only or ordering is not None:
        names += ("order", "order_complement")
    if ordering is not None:
        names += ("reverse_order", "reverse_order_complement", "tie", "tie_complement")
    if future is not None:
        names += ("future_event", "future_complement")
    sums = {name: [affine.ZERO, affine.ZERO] for name in names}
    moments = {name: [affine.ZERO, affine.ZERO] for name in predictions}
    supports = dict.fromkeys(predictions)
    counts = {}
    for i, side in enumerate(("lower", "upper")):
        count = 0
        channel_pieces = (triangular_envelopes.pieces(responses[k][0], measured, width, responses[k][1], side, budget)
                          for k, measured, width in affine._fitted(channels, withheld))
        for vertices, factors in affine._cells(domain, channel_pieces, budget):
            mass = polygon.integral(vertices, factors, budget)
            if not mass:
                continue
            count += 1
            sums["evidence"][i] = budget.fraction(sums["evidence"][i] + mass)
            if future is not None:
                channel, interval, width = future
                nominal, radius = responses[channel]
                prediction = triangular_prediction_integrals.envelope_masses(
                    vertices, factors, mass, nominal, radius, interval, width, budget)
                sums["future_event"][i] = budget.fraction(sums["future_event"][i] + prediction[i])
                outside = budget.fraction(mass - prediction[1 - i])
                sums["future_complement"][i] = budget.fraction(sums["future_complement"][i] + outside)
            extent = affine._extent(vertices, target, budget)
            certain_mass = affine._event_mass(vertices, factors, mass, target, extent, guaranteed, budget)
            possible_mass = (certain_mass if masses_only and target_error == 0 else
                             affine._event_mass(vertices, factors, mass, target, extent, possible, budget))
            inside = (certain_mass, possible_mass)
            sums["event"][i] = budget.fraction(sums["event"][i] + inside[i])
            outside = budget.fraction(mass - inside[1 - i])
            sums["complement"][i] = budget.fraction(sums["complement"][i] + outside)
            if ordering is not None:
                for name, pair in _order_masses(vertices, factors, mass, lag, lag_error, budget).items():
                    sums[name][i] = budget.fraction(sums[name][i] + pair[i])
                    complement = name + "_complement"
                    outside = budget.fraction(mass - pair[1 - i])
                    sums[complement][i] = budget.fraction(sums[complement][i] + outside)

            for name in predictions:
                form, radius = responses[name]
                left, right = extent if name is None else affine._extent(vertices, form, budget)
                if side == "upper":
                    bounds = budget.fraction(left - radius), budget.fraction(right + radius)
                    supports[name] = history._hull(supports[name], bounds)
                # A positive value uses the density bound with matching
                # direction. Multiplication by a negative reverses the bound.
                for j, shift in enumerate((-radius, radius)):
                    shifted = budget.fraction(form[0] + shift), form[1], form[2]
                    shifted_extent = budget.fraction(left + shift), budget.fraction(right + shift)
                    contribution = _signed_moment(vertices, factors, shifted, shifted_extent, i == j, budget)
                    moments[name][j] = budget.fraction(moments[name][j] + contribution)
        counts[side] = count

    def normalized(bounds):
        return tuple(budget.fraction(v / area) for v in bounds)

    result = {k: normalized(pair) for k, pair in sums.items()}
    if masses_only:
        return result, counts
    result.update({
        "moment": normalized(moments[None]), "support": supports[None],
        "prediction_moments": {k: normalized(moments[k]) for k in withheld},
        "prediction_supports": {k: supports[k] for k in withheld},
    })
    return result, counts


def integrate(axes, histories, channels, event, budget, withheld, *, prior_planes=(), ordering=None):
    """Bound normalized prior integrals, retaining signed moments and joint support."""
    check_profile(histories)
    domain, area = affine._prior_domain(axes, prior_planes, budget)
    totals, counts = {}, {}
    for name, (target, outputs) in histories.items():
        responses = {k: (affine._form(r, len(axes)), budget.fraction(r.approximation + r.structural))
                     for k, r in {None: target, **outputs}.items()}
        totals[name], counts[name] = _integrate_history(
            domain, area, responses, channels, event, budget, withheld, ordering)
    return totals, counts
