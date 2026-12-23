"""Compare model-conditional future reading supports for pairs of fitted physical worlds."""
from itertools import combinations

from ..core.codec import canonical
from ..core.errors import require
from ..numerics.closed_intervals import union
from . import continuous_history as history


def check_selection(names, withheld, channels):
    require(type(names) is list and 0 < len(names) <= len(withheld)
            and all(type(k) is str and k in withheld for k in names)
            and len(set(names)) == len(names), "PHYSICAL_POSTERIOR_DISCRIMINATION_CHANNELS")
    require(all(channels[k][2] > 0 for k in names), "PHYSICAL_POSTERIOR_DISCRIMINATION_BANDWIDTH")


def _future_support(row, name, width, budget):
    if "prediction_support_components" in row:
        components = row["prediction_support_components"][name]
    else:
        hull = row["prediction_supports"][name]
        components = [] if hull is None else [hull]
    require(components, "UNRESOLVED_OBLIGATION", "Missing prediction support with possible positive fitted evidence")
    # The triangular density vanishes at both ends of its support closure.
    return union((budget.fraction(lo - width), budget.fraction(hi + width)) for lo, hi in components)


def _distance(left, right, budget):
    """Minimum distance between two nonempty sorted unions of closed intervals."""
    i = j = 0
    best = None
    while i < len(left) and j < len(right):
        budget.tick()
        a, b = left[i]
        c, d = right[j]
        if b < c:
            gap = budget.fraction(c - b)
            i += 1
        elif d < a:
            gap = budget.fraction(a - d)
            j += 1
        else:
            return history.Q(0)
        best = gap if best is None else min(best, gap)
    return best


def report(names, withheld, channels, totals, priors, uncertain_channels, budget):
    """Compare marginals without requiring a history to receive positive weight in every prior."""
    widths = {name: channels[name][2] for name in names}
    fitted = set(channels).difference(withheld)
    worlds, supports, exact = {}, {}, {}
    size = 0

    def charge(record):
        nonlocal size
        budget.tick()
        size += len(canonical(record, budget.limits))
        require(size <= budget.limits.bytes, "BYTE_LIMIT", "Future reading support comparisons")

    for world, row in sorted(totals.items()):
        lo, hi = row["evidence"]
        if not hi:
            worlds[world] = {"fitted_evidence_status": "zero", "channels": None}
            continue
        status = "guaranteed-positive" if lo > 0 else "possibly-positive"
        channels_report = {}
        supports[world] = {}
        exact[world] = {}
        fitted_exact = fitted.isdisjoint(uncertain_channels[world])
        for name in names:
            components = _future_support(row, name, widths[name], budget)
            supports[world][name] = components
            exact[world][name] = fitted_exact and name not in uncertain_channels[world]
            channels_report[name] = {
                "support_kind": "exact-closure" if exact[world][name] else "outer-enclosure",
                "future_reading_support": [history._wire(piece) for piece in components]}
        worlds[world] = {"fitted_evidence_status": status, "channels": channels_report}
        charge(worlds[world])

    pairs = []
    positive_pairs = separated_positive_pairs = 0
    for left, right in combinations(supports, 2):
        margins = {}
        separated = unresolved = False
        for name in names:
            gap = _distance(supports[left][name], supports[right][name], budget)
            if gap > 0:
                margins[name] = {"status": "disjoint", "separation_margin_lower_bound": history._text_q(gap)}
                separated = True
            elif exact[left][name] and exact[right][name]:
                margins[name] = {"status": "overlapping-exact-closures"}
            else:
                unresolved = True
                margins[name] = {"status": "unresolved-overlapping-enclosures"}
        guaranteed = totals[left]["evidence"][0] > 0 and totals[right]["evidence"][0] > 0
        positive_pairs += guaranteed
        separated_positive_pairs += guaranteed and separated
        if separated:
            decision = "separated-by-at-least-one-channel"
        elif unresolved:
            decision = "unresolved-overlapping-enclosures"
        else:
            decision = "no-individually-disjoint-channel"
        pair = {"worlds": [left, right], "both_fitted_evidences_guaranteed_positive": guaranteed,
                "status": decision, "channels": margins}
        charge(pair)
        pairs.append(pair)

    out = {"method": "pairwise-closed-support-of-future-triangular-readings/v1",
           "units": "canonical-output-units-of-each-registered-instrument",
           "pair_scope": "all-worlds-with-possibly-positive-fitted-evidence",
           "separation_rule": "one-disjoint-channel-suffices-conditional-on-positive-fitted-evidence",
           "channels": names, "triangular_half_widths": {k: history._text_q(v) for k, v in widths.items()},
           "worlds": worlds, "prior_candidates": {p: [w for w in supports if weights[w] > 0]
                                                   for p, weights in priors.items()},
           "pairs": pairs, "guaranteed_positive_pairs": positive_pairs,
           "separated_guaranteed_positive_pairs": separated_positive_pairs,
           "pairs_conditional_on_unresolved_positivity": len(pairs) - positive_pairs,
           "withheld_observed_values_used": False, "independent_acquisition_established": False,
           "causal_identification_established": False, "empirical_qualification_established": False,
           "training_reward_eligible": False}
    canonical(out, budget.limits)
    return out
