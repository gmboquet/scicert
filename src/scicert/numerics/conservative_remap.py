"""Convert exact swept support intersections into finite-volume amounts and error bounds."""
from fractions import Fraction

from scicert.core.errors import require
from .rational import format_q


def assess_overlap(source_volume, receiver_volume, overlaps, source_time, receiver_time,
                   inputs, submitted, *, intensive, duration, target, tolerance, budget):
    """Extensive means are per active cell window. Intensive means are per swept volume."""
    integrated = {s:budget.fraction(value*(source_volume[s] if intensive else source_time[s]))
                  for s,(value,_) in inputs.items()}
    totals = {cell:Fraction(0) for cell in submitted}
    uncertainties = totals.copy()
    for (s,d), volume in overlaps.items():
        totals[d] = budget.fraction(totals[d] + integrated[s]*volume/source_volume[s])
        # The unknown variation has zero integral over its full donor support.
        # Its integral on a subset is bounded both there and on the complement.
        contribution = inputs[s][1]*min(volume,source_volume[s]-volume)
        uncertainties[d] = budget.fraction(uncertainties[d]+contribution)
    total = budget.fraction(sum(integrated.values()))
    require(total == sum(totals.values()), "MOVING_GRID_NONCONSERVATIVE_OPERATOR")
    receivers = {}
    candidate_total = Fraction(0)
    for d, amount in totals.items():
        measure = receiver_volume[d] if intensive else receiver_time[d]
        center = budget.fraction(amount/measure)
        radius = budget.fraction(uncertainties[d]/measure)
        candidate = submitted[d]
        candidate_total = budget.fraction(candidate_total + candidate*measure)
        difference = abs(candidate-center)
        receivers[d] = {
            'mapped_value':format_q(center),'source_consistent_interval':[format_q(center-radius),format_q(center+radius)],
            'candidate':format_q(candidate),'absolute_error_lower':format_q(max(Fraction(0),difference-radius)),
            'absolute_error_upper':format_q(difference+radius)}
    lower = Fraction(receivers[target]["absolute_error_lower"])
    upper = Fraction(receivers[target]["absolute_error_upper"])
    imbalance = budget.fraction((candidate_total-total)/duration)
    if imbalance:
        status = "CANDIDATE_NOT_CONSERVATIVE"
    elif upper <= tolerance:
        status = "QOI_WITHIN_TOLERANCE"
    elif lower > tolerance:
        status = "QOI_OUTSIDE_TOLERANCE"
    else:
        status = "INCONCLUSIVE_SUBCELL_VARIATION"
    return {"status":status, "destination":receivers, "mapped_time_mean_inventory":format_q(total/duration),
            "candidate_time_mean_inventory":format_q(candidate_total/duration), "candidate_inventory_imbalance":format_q(imbalance),
            "operator_preserves_nonnegative_means":True, "source_density_nonnegative_under_adopted_envelopes":all(
                integrated[s]/source_volume[s] >= delta for s,(_,delta) in inputs.items()),
            "candidate_all_values_nonnegative":all(v>=0 for v in submitted.values()),
            "local_intervals_are_marginal":True, "global_reconstruction_conservation_error":"0/1"}
