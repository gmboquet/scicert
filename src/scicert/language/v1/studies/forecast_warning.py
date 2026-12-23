"""Post-issue warning ledger on a registered site-by-cycle calendar.

An upper bound on coverage need not be attainable by any forecaster.
Timing, input-supported and restricted-information relaxations are
reported separately, with witnesses and their assumptions.
"""
from collections import Counter, defaultdict
from fractions import Fraction as Q

from scicert.core.codec import raw_digest
from scicert.numerics.warning_capacity import (
    CapacityCycle, CapacityDeadline, match_events, paired_warning_ceiling,
)
from ..physical_source import _text
from . import encoded
from .balance import require
from .experiment import count, fields
from .forecast_policy import ArchiveClock
from .forecast_score import HOUR, SUPPRESSED, _need

RULES = {
    "group": "first_high_after_separation",
    "comparison": "at_or_above",
    "lead": "both_onset_and_first_native_high",
    "repeat": "first_send_per_cycle_and_first_match_per_group",
    "ties": "retain_all_peak_hours_choose_earliest",
    "gap": "censor_missing_never_quiet",
    "exposure": "all_sites_both_deadlines",
    "views": "phase_and_three_probability_bands",
}


def specification(node, clock=None, rules=None):
    props = fields(node, "clock search_states earliest_delivery_s latest_delivery_s separation_hours "+" ".join(RULES))
    declared = ArchiveClock.from_source(props["clock"])
    if clock is not None:
        require(declared == clock, "The warning clock and storm inputs must agree", node)
    for key, value in RULES.items():
        require(_text(props[key]) == value, "Unsupported warning rule for "+key, props[key])
    a, b = (count(props[k], 0, 7200) for k in ("earliest_delivery_s", "latest_delivery_s"))
    gap = count(props["separation_hours"], 6, 720)
    require(a <= b, "Inverted delivery interval", node)
    if rules is not None:
        require(rules.event_separation_hours == gap and rules.clock == declared,
                "Grouping or cutoff differs from held gauge policy", node)
    return {**RULES, "clock": declared.wire(), "search_states": count(props["search_states"], 0, 9999),
            "separation_hours": gap, "earliest_delivery_s": a, "latest_delivery_s": b}


def _hourly(site, issue, level, references, bounds):
    """Keep point estimates separate from simultaneous calibrated intervals."""
    values, bands, missing = [], [], []
    for hour in range(1,7):
        key = site, issue+hour*HOUR
        x = references.get(key, (None,))[0]
        values.append(x)
        if x is None:
            missing.append(hour)
        if x is None or key not in bounds:
            bands.append(None)
        else:
            e = bounds[key][0]
            bands.append((max(Q(0), x-e), x+e))
    peak = max((v for v in values if v is not None), default=None)
    equal = [i for i,v in enumerate(values,1) if v is not None and v == peak]
    nominal = [i for i,x in enumerate(values,1) if level is not None and x is not None and x >= level]
    possible, forced = [], []
    if level is not None:
        for i,pair in enumerate(bands,1):
            if pair is None or pair[1] >= level:
                possible.append(i)
            if pair is not None and pair[0] >= level:
                forced.append(i)
    classification = ("threshold_open" if level is None else "certain_high" if forced
                      else "certain_quiet" if not possible else "indeterminate")
    return [missing, equal, None if missing or not equal else equal[0],
            nominal[0] if nominal else None, possible[0] if possible else None,
            forced[0] if forced else None, classification]


def _lead(key, group, first, qualified, case, archive, delay, minimum):
    site, at = key
    a,b = delay
    observed = None if first is None else first-at
    nominal = case["onset"]-at
    # A known early high prevents useful lead. Censored prior support
    # may invalidate a guarantee but cannot rule out a later first high.
    possible = nominal-a >= minimum and (observed is None or observed-a >= minimum)
    guaranteed = qualified and observed is not None and min(nominal, observed)-b >= minimum
    continuity = "supported" if qualified else "open"
    if archive is not None:
        original = archive["matches"][site][str(at)]
        _need(original["group"] == group and original["first_high_sample"] == first
              and original["continuity_and_sampled_lead_ok"] == qualified, "Changed native timing evidence")
        reasons = original["reason"].split("|")
        continuity = original["reason"]
        if "prior_high" in reasons or original.get("confirmed_absence", False):
            possible = False
        if archive["cases"][group]["prior_unknown_offsets_h"]:
            guaranteed = False
            continuity += "|group_history_open"
    _need(not guaranteed or possible, "Inconsistent possible and supported lead")
    return possible, guaranteed, nominal, observed, continuity


def _availability(row, archive):
    on_time = archive is None or archive["clocks"][str(row["cycle"])][f'by{row["offset_hours"]}']
    return bool(row["hourly"]) and not row["late_inputs"] and on_time


def _visible(row, ready, cutoff):
    if not ready:
        return "unavailable"
    lo, hi = row["lower"], row["upper"]
    _need(type(lo) is Q and type(hi) is Q and 0 <= lo <= hi <= 1, "Missing joint probability limits")
    return "above" if lo >= cutoff else "below" if hi < cutoff else "straddles"


COLUMNS = ("journal_index", "site", "cycle_utc_s", "offset_hours", "issue_utc_s", "cutoff_utc_s",
           "action", "reason", "disposition", "class_after_no_send", "eligible_prediction",
           "group", "onset_lead_s", "sample_lead_s", "continuity", "possible_lead", "guaranteed_lead",
           "missing_hours", "observed_peak_ties_h", "complete_peak_h", "first_observed_high_h",
           "first_possible_high_h", "guaranteed_high_by_h", "hourly_support")


def _compress(table):
    """Eliminate forced no-sends using the FULL calendar before component search.

    Early classes are reached unconditionally. Late classes include the early
    view and so all members are reached together after an early non-send.
    A single non-event, ineligible deadline or repeated target therefore
    forbids sending for the whole class whenever reached. This reduction is
    specific to single-group clocks and the nested late view used here.
    """
    by_class = defaultdict(list)
    for pair in table:
        for phase, row in ((5, pair.early), (6, pair.active_late)):
            by_class[phase, row.information_class].append(row.possible_events)
    forbidden = set()
    for key, opportunities in by_class.items():
        _need(all(len(events) <= 1 for events in opportunities), "Overlapping warning groups")
        targets = set().union(*opportunities)
        if len(targets) != len(opportunities):
            forbidden.add(key)

    def update(phase, row):
        if (phase,row.information_class) not in forbidden:
            return row
        return CapacityDeadline(row.slot, row.information_class, frozenset())

    retained = []
    for pair in table:
        early, late = update(5, pair.early), update(6, pair.active_late)
        if early.possible_events or late.possible_events:
            retained.append(CapacityCycle(pair.cycle, early, late))
    return tuple(retained), sorted(forbidden)


def ledger(slots, cases, matches, references, bounds, archive, policy, minimum, cutoff, counts):
    """Reconcile every site/issue including non-events before asking about capacity."""
    rows, used, summary = [], set(), Counter()
    phases, views = {}, {}
    graphs = {name: {g: defaultdict(set) for g in cases} for name in
              ("timing_possible", "timing_guaranteed", "inputs_possible", "inputs_guaranteed")}
    margin = policy["clock"]["publication_reserve_s"]
    delay = policy["earliest_delivery_s"], policy["latest_delivery_s"]
    last = {}
    for case in sorted(cases.values(), key=lambda c:c["onset"]):
        site = case["site"]
        previous = last.get(site)
        _need(previous is None or case["onset"]-previous > policy["separation_hours"]*HOUR,
              "Grouped onsets violate the separation rule")
        last[site] = case["onset"]
    for key in sorted(slots, key=lambda k:(k[1],k[0])):
        index,row = slots[key]
        site,issue = key
        cycle,offset = row["cycle"], row["offset_hours"]
        ready = _availability(row, archive)
        band = _visible(row, ready, cutoff)
        cell = site, cycle
        if offset == 5:
            views[cell] = band
        else:
            band = views[cell]+"/"+band
        match = matches.get(key)
        group = elapsed = sampled = possible = guaranteed = None
        continuity = "outside_registered_groups"
        if match is not None:
            group, first, qualified, _ = match
            possible, guaranteed, elapsed, sampled, continuity = _lead(
                key, group, first, qualified, cases[group], archive, delay, minimum)
            for name, enabled in (("timing_possible",possible), ("timing_guaranteed",guaranteed),
                                  ("inputs_possible",possible and ready), ("inputs_guaranteed",guaranteed and ready)):
                if enabled:
                    graphs[name][group][cell].add(offset)
        opportunities = frozenset({group} if group and possible and ready else ())
        phases[site,cycle,offset] = CapacityDeadline(str(index), band, opportunities)
        if row["action"] == "send":
            if group is None:
                disposition = "outside"
            elif group in used:
                disposition = "duplicate"
            else:
                used.add(group)
                disposition = ("unavailable_send" if not ready else "guaranteed" if guaranteed
                               else "possible_only" if possible else "short")
        elif row["reason"] == SUPPRESSED:
            disposition = "suppressed"
        else:
            disposition = row["action"]
        support = _hourly(site,issue,row["threshold"],references,bounds)
        summary[disposition] += 1
        summary["eligible_quiet_opportunity"] += bool(ready and group is None and row["action"] == "quiet")
        summary["suppressed_prediction_unavailable"] += bool(disposition == "suppressed" and not ready)
        summary["censored_peak"] += bool(support[0])
        summary["tied_observed_peak"] += len(support[1]) > 1
        summary["outside_group"] += group is None
        summary["missing_eligible_prediction"] += not ready
        summary["hourly_"+support[-1]] += 1
        rows.append([index,site,cycle,offset,issue,issue-margin,row["action"],row["reason"],disposition,
                     band,ready,group,elapsed,sampled,continuity,possible,guaranteed,*support])
    _need(len(rows) == counts["deadlines"] == len(views)*2 and summary["outside"] == counts["outside"]
          and summary["duplicate"] == counts["duplicates"] and summary["suppressed"] == counts["alarms"] -
          sum(1 for _,r in slots.values() if r["action"] == "send" and r["offset_hours"] == 6)
          and sum(summary[x] for x in ("outside","duplicate","unavailable_send","guaranteed","possible_only","short"))
          == counts["alarms"], "Independent deadline ledger does not reconcile")
    raw = encoded([list(COLUMNS),rows])
    capacity = {key: match_events(edges) for key,edges in graphs.items()}
    # The generic matcher uses cycle_index for a cycle key. These keys
    # are absolute epoch seconds, not row numbers in the UK archive.
    for result in capacity.values():
        for witness in result["assignment"]:
            witness["cycle_utc_s"] = witness.pop("cycle_index")
            witness["issue_utc_s"] = witness["cycle_utc_s"] + HOUR*witness["phase"]
    table = tuple(CapacityCycle(f"{site}/{cycle}", phases[site,cycle,5], phases[site,cycle,6])
                  for site,cycle in sorted(views))
    retained, forbidden = _compress(table)
    constrained = paired_warning_ceiling(retained, max_search_states=policy["search_states"])
    constrained.update(census_cycles=len(table), retained_cycles=len(retained),
                       forced_non_send_when_reached=[list(row) for row in forbidden])
    upper = min(constrained["upper"], capacity["inputs_possible"]["maximum_timely_warnings"])
    _need(constrained["lower"] <= upper, "Inconsistent input or policy capacities")
    constrained["upper"] = upper
    if upper == constrained["lower"]:
        constrained["status"] = "OPTIMAL"
    constrained["scope"] = ("Deterministic policies seeing only the specified early probability band and "
                            "late band after a non-send, with no outside, duplicate or untimely sends. "
                            "Labels are available to the optimizer alone. This is an optimistic bound.")
    return dict(columns=list(COLUMNS), rows=rows, ledger_sha256=raw_digest(raw), counts=dict(summary),
                useful_event_ceiling=capacity, restricted_policy=constrained,
                insufficient_even_with_perfect_labels=capacity["timing_possible"]["maximum_timely_warnings"] < len(cases),
                primary_groups=len(cases), groups_without_send=sorted(set(cases)-used),
                actual_warning_receipt="OPEN", independent_64_event_claim=False,
                scope="Conditional on the registered groups. Guaranteed means supported sampled lead under the "
                      "declared delay interval. Hourly discharge and native point labels are distinct. "
                      "Inputs require a complete on-time prediction from this model. Missing archive evidence "
                      "cannot prove that no forecaster could have warned. No general information bound is claimed.")
