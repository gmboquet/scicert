"""Exact likelihoods and posterior moment numerators on a common affine history.

Each fitted triangular error density is affine on either side of its mode.
Intersecting those pieces in the shared coordinates gives convex polygons
on which the joint density is a product of affine forms.
"""
from fractions import Fraction

from ..core.errors import require
from ..numerics import affine_polygon as polygon, triangular_envelopes, triangular_prediction_integrals
from . import continuous_history as history


ZERO = Fraction(0)
ONE = Fraction(1)


def check_profile(histories):
    """Check effective responses after exact cancellation of shared latent terms."""
    for target, outputs in histories.values():
        for response in (target, *outputs.values()):
            require(response.approximation == 0 and response.structural == 0
                    and all(not coefficient or sum(power) <= 1 for power, coefficient in response.terms.items()),
                    "UNSUPPORTED_EXACT_AFFINE_HISTORY")


def _form(response, dimensions):
    terms = response.terms
    require(all(len(powers) == dimensions for powers in terms), "UNSUPPORTED_EXACT_AFFINE_HISTORY")
    if dimensions == 1:
        return terms.get((0,), ZERO), terms.get((1,), ZERO), ZERO
    return terms.get((0, 0), ZERO), terms.get((1, 0), ZERO), terms.get((0, 1), ZERO)


def _fitted(channels, withheld):
    for name, (_, measured, width) in channels.items():
        if name not in withheld:
            require(measured is not None, "UNRESOLVED_OBLIGATION", "Missing fitted channel")
            yield name, measured, width


def _cells(domain, channel_pieces, budget):
    cells = [(domain, ())]
    for pieces in channel_pieces:
        next_cells = []
        for vertices, factors in cells:
            for density, planes in pieces:
                piece = vertices
                for plane in planes:
                    piece = polygon.clip(piece, plane, budget)
                # A constant density leaves the positive-area parent intact.
                # Discard lower-dimensional intersections before the next split.
                if not planes or (len(piece) >= 3 and polygon.integral(piece, (), budget)):
                    next_cells.append((piece, (*factors, density)))
        cells = next_cells
        if not cells:
            break
    return cells


def _extent(vertices, form, budget):
    values = [polygon.value(form, p, budget) for p in vertices]
    return min(values), max(values)


def _event_mass(vertices, factors, mass, target, extent, event, budget):
    lo, hi = event
    if hi < lo:
        return ZERO
    if lo <= extent[0] and extent[1] <= hi:
        return mass
    if hi < extent[0] or extent[1] < lo:
        return ZERO
    c, a, b = target
    above = polygon.clip(vertices, (budget.fraction(c - lo), a, b), budget)
    inside = polygon.clip(above, (budget.fraction(hi - c), -a, -b), budget)
    return polygon.integral(inside, factors, budget)


def _integrate_history(domain, area, target, outputs, channels, event, ordering, withheld, budget, *,
                       future=None, masses_only=False):
    evidence = event_mass = order_mass = moment = ZERO
    future_mass = ZERO
    support = None
    predictions = () if masses_only else withheld
    prediction_moments = dict.fromkeys(predictions, ZERO)
    prediction_supports = dict.fromkeys(predictions)
    lag = None
    if ordering is not None:
        first, second = (outputs[name] for name in ordering)
        lag = tuple(budget.fraction(b - a) for a, b in zip(first, second, strict=True))

    count = 0
    channel_pieces = (triangular_envelopes.pieces(outputs[name], measured, width, ZERO, "lower", budget)
                      for name, measured, width in _fitted(channels, withheld))
    for vertices, factors in _cells(domain, channel_pieces, budget):
        mass = polygon.integral(vertices, factors, budget)
        if not mass:
            continue
        count += 1
        evidence = budget.fraction(evidence + mass)
        if future is not None:
            channel, interval, width = future
            selected, _ = triangular_prediction_integrals.envelope_masses(
                vertices, factors, mass, outputs[channel], ZERO, interval, width, budget)
            future_mass = budget.fraction(future_mass + selected)
        target_extent = _extent(vertices, target, budget)
        if not masses_only:
            support = history._hull(support, target_extent)
            moment = budget.fraction(moment + polygon.integral(vertices, (*factors, target), budget))
        contribution = _event_mass(vertices, factors, mass, target, target_extent, event, budget)
        event_mass = budget.fraction(event_mass + contribution)
        if lag is not None:
            if any(lag[1:]):
                # The zero level of a nonconstant affine lag has zero area.
                ordered = polygon.clip(vertices, lag, budget)
                order_mass = budget.fraction(order_mass + polygon.integral(ordered, factors, budget))
            elif lag[0] > 0:
                order_mass = budget.fraction(order_mass + mass)
        for name in predictions:
            form = outputs[name]
            prediction_supports[name] = history._hull(prediction_supports[name], _extent(vertices, form, budget))
            prediction_moments[name] = budget.fraction(
                prediction_moments[name] + polygon.integral(vertices, (*factors, form), budget))

    def normalized(amount):
        value = budget.fraction(amount / area)
        return value, value

    other_orders = {}
    if lag is not None:
        tie = ZERO if any(lag) else evidence
        reverse = budget.fraction(budget.fraction(evidence - order_mass) - tie)
        for name, amount in (("reverse_order", reverse), ("tie", tie)):
            other_orders[name] = normalized(amount)
            other_orders[name + "_complement"] = normalized(budget.fraction(evidence - amount))
    result = {
        "evidence": normalized(evidence),
        "event": normalized(event_mass),
        "complement": normalized(budget.fraction(evidence - event_mass)),
    }
    if lag is not None:
        result.update(order=normalized(order_mass), order_complement=normalized(budget.fraction(evidence - order_mass)),
                      **other_orders)
    if not masses_only:
        result.update({
            "moment": normalized(moment),
            "support": support,
            "prediction_moments": {k: normalized(v) for k, v in prediction_moments.items()},
            "prediction_supports": prediction_supports,
        })
        if lag is None:
            result.update(order=history.ZERO, order_complement=history.ZERO)
    if future is not None:
        result.update(future_event=normalized(future_mass),
                      future_complement=normalized(budget.fraction(evidence - future_mass)))
    return result, count


def _prior_domain(axes, prior_planes, budget):
    dimensions = len(axes)
    require(dimensions in (1, 2), "UNSUPPORTED_EXACT_AFFINE_HISTORY")
    x0, x1 = axes[0]
    y0, y1 = axes[1] if dimensions == 2 else (ZERO, ONE)
    require(x0 <= x1 and y0 <= y1, "CONTINUOUS_HISTORY_AXIS")
    domain = [(x0, y0), (x1, y0), (x1, y1), (x0, y1)]
    for plane in prior_planes:
        require(dimensions == 2 or plane[2] == 0, "UNSUPPORTED_EXACT_AFFINE_HISTORY")
        domain = polygon.clip(domain, plane, budget)
    area = polygon.integral(domain, (), budget)
    require(area > 0, "UNRESOLVED_OBLIGATION", "Conditioning prior has zero area")
    return domain, area


def integrate(axes, histories, channels, event, budget, ordering, withheld, *, prior_planes=()):
    """Integrate over the uniform prior restricted to the supplied affine half-planes.

    In one dimension the extra coordinate has unit length and all scientific
    forms are constant along it. The returned counts cover positive-mass
    likelihood cells in each history. Supports include their boundary limits.
    """
    check_profile(histories)
    dimensions = len(axes)
    domain, area = _prior_domain(axes, prior_planes, budget)
    totals, counts = {}, {}
    for name, (target, outputs) in histories.items():
        forms = {k: _form(response, dimensions) for k, response in outputs.items()}
        totals[name], counts[name] = _integrate_history(
            domain, area, _form(target, dimensions), forms, channels, event, ordering, withheld, budget)
    return totals, counts
