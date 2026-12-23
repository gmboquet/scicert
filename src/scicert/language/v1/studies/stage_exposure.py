"""Exposure-preserving comparisons, conditional on the previously published issue file."""

from collections import Counter, defaultdict
from fractions import Fraction as Q

from scicert.numerics.dated_secant import enclosure

from .balance import wire
from .stage_archive import HORIZONS, LAGS


def _divide(value, n):
    return wire(Q(value, n)) if n else None


def _book():
    return {"counts": Counter(), "losses": Counter(), "warning": Counter(), "danger": Counter()}


def _point_loss(record, observed):
    lo, hi = record["lo"], record["hi"]
    # Central 90% interval score in metres. Report misses on the physical scale.
    return hi-lo + 20 * max(0, lo-observed, observed-hi)


def _point(book, status, parent, new, target, lags, seconds, issue):
    counts = book["counts"]
    counts["targets"] += 1
    counts[status] += 1
    if status != "paired":
        return
    y = target[2]
    base, one, three, _ = [row[2] for row in lags]
    estimates = {"candidate": new["mean"], "parent": parent["mean"], "persistence": base,
                 "trend1": base + (base-one)*Q(seconds, 3600),
                 "trend3": base + (base-three)*Q(seconds, 10800)}
    initial, lagged = lags[:2]
    # Nominal-clock and measurement-clock trends differ even with identical observations.
    target_time = issue+seconds
    aligned = enclosure((lagged[0], one, one), (initial[0], base, base), (target_time, target_time),
                        down=Q(0), up=Q(0))
    estimates["dated_trend"] = aligned["linear"][0]
    losses = book["losses"]
    for name, value in estimates.items():
        losses[name+"_mae_m"] += abs(value-y)
        losses[name+"_bias_m"] += value-y
        losses[name+"_mse_m2"] += (value-y)**2
    for name, forecast in (("candidate", new), ("parent", parent)):
        losses[name+"_interval_score_m"] += _point_loss(forecast, y)
        counts[name+"_inside"] += forecast["lo"] <= y <= forecast["hi"]
        counts[name+"_above_band"] += y > forecast["hi"]
        counts[name+"_below_band"] += y < forecast["lo"]
    change = abs(estimates["trend1"]-y) - abs(estimates["candidate"]-y)
    clock_gain = abs(estimates["trend1"]-y) - abs(estimates["dated_trend"]-y)
    losses["nominal_minus_dated_mae_m"] += clock_gain
    counts["dated_harm"] += clock_gain < 0
    counts["dated_gain"] += clock_gain > 0
    counts["trend1_better"] += change < 0
    counts["candidate_better"] += change > 0
    counts["same_absolute_error"] += change == 0


def _score_table(book):
    counts = book["counts"]
    n, missing = counts["paired"], counts["targets"] - counts["paired"]
    sums = book["losses"]
    gain = sums["trend1_mae_m"] - sums["candidate_mae_m"]
    return {"counts": dict(counts), "unpaired": missing,
            "means": {key: _divide(value, n) for key, value in sums.items()},
            "paired_fraction": _divide(n, counts["targets"]),
            "candidate_coverage": _divide(counts["candidate_inside"], n),
            "parent_coverage": _divide(counts["parent_inside"], n),
            "paired_gain_over_trend1_m": _divide(gain, n),
            "unpaired_mean_gain_for_full_tie_m": _divide(-gain, missing) if n else None}


def _status(plan, usable, old, new, target, lags):
    if old is None:
        return "parent_absent"
    if new is None:
        return "candidate_absent"
    if not usable:
        return "unavailable_initial_state"
    eps = plan["file_tolerance"]
    if any(abs(r["persistence"] - lags[0][2]) > eps for r in (old, new)):
        return "initial_state_disagrees"
    if target is None:
        return "unmatched_reported_target" if any(r["reported"] is not None for r in (old, new)) else "no_target"
    if any(r["reported"] is None or abs(r["reported"] - target[2]) > eps for r in (old, new)):
        return "target_join_disagrees"
    return "paired"


def _outcome(plan, issue, level, msg, future, targets, base):
    high = next((r for r in future if r[2] >= level), None)
    times = [issue, *(r[0] for r in future), issue+7200]
    max_gap = max(b-a for a, b in zip(times, times[1:]))
    adequate = len(future) >= plan["minimum_samples"] and max_gap <= plan["maximum_gap"]
    state = "high" if high is not None else "quiet" if adequate else "unknown"
    # The release scores any future reading, but model draws cover only four target instants.
    exact = [point for point, h in zip(targets, HORIZONS, strict=True)
             if point is not None and point[0] == issue+h]
    discrete = "high" if any(x[2] >= level for x in exact) else "quiet" if len(exact) == len(HORIZONS) else "unknown"
    alarms = "missing" if msg is None else "alert" if msg["probability"] >= plan["probability"] else "silent"
    start = None if high is None else high[0]
    consistent = msg is not None and (msg["reported_start"], msg["reported_count"], msg["reported_event"]) == (
        start, len(future), high is not None)
    if base is not None and msg is not None:
        consistent = consistent and msg["reported_above"] == (base[2] >= level)
    at_risk = "base_unavailable" if base is None else "already_high" if base[2] >= level else "below"
    detail = {"any_sample": state, "four_instants": discrete, "action": alarms, "initial": at_risk,
              "report_agrees": consistent, "samples": len(future), "max_gap_s": wire(max_gap)}
    if high is not None and alarms == "alert" and at_risk == "below":
        # A low at issue or later brackets a first *sampled* high under continuity and no hidden excursions.
        prior = [r for r in future if r[0] < start]
        low = prior[-1] if prior else base
        allowance = plan["message_latency"] + plan["action_time"]
        detail["bracket_lines"] = [low[3], high[3]]
        detail["conditional_remaining_s"] = [wire(low[0]-issue-allowance), wire(start-issue-allowance)]
        detail["delivery_evidenced"] = False
    return detail


def _warning(counter, detail, msg):
    outcome, discrete = detail["any_sample"], detail["four_instants"]
    counter["scheduled"] += 1
    counter["calendar_"+outcome] += 1
    counter["four_"+discrete] += 1
    counter["state_"+detail["initial"]] += 1
    counter["action_"+detail["action"]] += 1
    counter["any_high_but_four_quiet"] += outcome == "high" and discrete == "quiet"
    if msg is None:
        counter["no_message_"+outcome] += 1
        return
    counter["submitted_"+outcome] += 1
    if not detail["report_agrees"]:
        counter["outcome_metadata_conflict"] += 1
        return
    counter["matched_"+outcome+"_"+detail["action"]] += 1
    if detail["initial"] == "below":
        counter["below_"+outcome+"_"+detail["action"]] += 1
    for name, state in (("any", outcome), ("four", discrete)):
        if state != "unknown":
            counter[name+"_scored"] += 1
            counter[name+"_loss"] += (msg["probability"] - int(state == "high"))**2
    if "conditional_remaining_s" in detail:
        lo, hi = map(Q, detail["conditional_remaining_s"])
        counter["scenario_sufficient" if lo >= 0 else "scenario_short" if hi < 0 else "scenario_open"] += 1


def _warnings(counter):
    counts = {k: v for k, v in counter.items() if not k.endswith("_loss")}
    return {"counts": counts,
            "archive_window_brier": _divide(counter["any_loss"], counter["any_scored"]),
            "exact_four_instant_brier": _divide(counter["four_loss"], counter["four_scored"])}


def summarize(plan, clock, gauge, parent, revised, messages):
    periods = defaultdict(_book)
    ledger = []
    for issue in clock:
        groups = ["all", "event" if plan["start"] <= issue < plan["stop"] else "outside"]
        lags = [gauge.at(issue-lag, plan["maximum_age"]) for lag in LAGS]
        usable = all(r is not None for r in lags)
        submitted = [((issue, s) in revised) for s in HORIZONS]
        initial = lags[0]
        if usable:
            change = initial[2]-lags[1][2]
            limb = "rising" if change > 0 else "falling" if change < 0 else "flat"
            age = "fresh" if issue-initial[0] <= plan["cadence"] else "delayed"
        else:
            limb, age = "unavailable", "unknown"
        for group in groups:
            counts = periods[group]["counts"]
            counts["scheduled"] += 1
            counts["usable_lags"] += usable
            counts["submitted"] += any(submitted)
            counts["incomplete_horizons"] += any(submitted) and not all(submitted)
            counts["missing_issue"] += not any(submitted)
            counts["absent_despite_lags"] += usable and not any(submitted)
            counts["submitted_without_lags"] += not usable and any(submitted)
        targets, points = [], []
        for seconds in HORIZONS:
            old, new = parent.get((issue, seconds)), revised.get((issue, seconds))
            target = gauge.target(issue+seconds, plan["target_tolerance"])
            targets.append(target)
            status = _status(plan, usable, old, new, target, lags)
            offset = None if target is None else wire(target[0]-issue-seconds)
            points.append([old["line"] if old else None, new["line"] if new else None,
                           target[3] if target else None, offset, status])
            for group in groups:
                for key in (group, f"{group}/lead/{seconds}", f"{group}/limb/{limb}", f"{group}/age/{age}"):
                    _point(periods[key], status, old, new, target, lags, seconds, issue)
        future = gauge.future(issue)
        thresholds = {}
        for label, level in plan["levels"].items():
            msg = messages.get((issue, label))
            info = _outcome(plan, issue, level, msg, future, targets, initial)
            thresholds[label] = {"line": msg["line"] if msg else None, **info}
            for group in groups:
                _warning(periods[group][label], info, msg)
        ledger.append({"issue_utc_s": issue, "lag_lines": [r[3] if r else None for r in lags],
                       "points": points, "thresholds": thresholds})
    summary = {}
    for key, group in sorted(periods.items()):
        item = _score_table(group)
        if "/" not in key:
            item["thresholds"] = {label: _warnings(group[label]) for label in plan["levels"]}
        summary[key] = item
    return {"status": "OPEN", "method": "release_tables_and_registered_calendar",
            "scope": "Retrospective reconstruction on exposed stage and message files",
            "opportunities": len(ledger), "horizons_s": list(HORIZONS), "lags_s": list(LAGS),
            "summary": summary, "ledger": ledger, "actual_delivery_established": False,
            "prospective_forecast_established": False, "independent_storm_count_established": False,
            "open": ["archive availability is a proxy", "threshold selection and model family exposed",
                     "no independently signed issue, initial state or delivery",
                     "no assured continuity between observations", "no unscored-point error bound"]}
