"""Time-separated ensemble forecasts and field scoring for a declared catchment network."""
from collections import Counter
from datetime import datetime, timedelta, timezone
from fractions import Fraction as Q
from hashlib import sha256
from types import MappingProxyType

from scicert.core.codec import raw_digest
from ..ast import LanguageError
from ..physical_source import _text
from ..types import unit_info
from . import REVIEW, _base, encoded
from .balance import require, wire
from .experiment import count, fields
from .forecast_dynamics import distribution
from .forecast_model import compile_model
from .forecast_polynomial import OpenBound
from .forecast_policy import LEGACY_CLOCK, StormAllocation
from .inverse import number
from .workflow import literal

PROFILE = "catchment-forecast/v1"
EPOCH = datetime(1970, 1, 1, tzinfo=timezone.utc)
MAX_FIELD_FILE = 128 * 1024 * 1024


def _seconds(node):
    q = number(node, unit_info("s")[0])
    require(q.denominator == 1 and 0 < q <= 21600, "Use integral seconds within six hours", node)
    return int(q)


def _schedule(props):
    sites = literal(props["sites"])
    require(type(sites) is list and 1 <= len(sites) <= 256
            and all(type(k) is str and k.strip() == k and 0 < len(k) <= 64 for k in sites)
            and len(set(sites)) == len(sites), "Name each station once", props["sites"])
    raw = _text(props["first_cycle"])
    try:
        date = datetime.strptime(raw, "%Y-%m-%dT%H:%M:%SZ").replace(tzinfo=timezone.utc)
    except ValueError as exc:
        raise LanguageError("FORECAST_CLOCK", "Use a UTC cycle in YYYY-MM-DDTHH:MM:SSZ form",
                            props["first_cycle"].span) from exc
    first = (date - EPOCH) // timedelta(seconds=1)
    n = count(props["cycles"], 1, 9999)
    require(first % 21600 == 0 and n * len(sites) <= 100000,
            "Start at a six-hour UTC cycle and limit the roster to 100000 site-cycles", props["cycles"])
    return tuple(sites), tuple(first + 21600 * i for i in range(n))


def _frozen(value):
    if isinstance(value, Q):
        return wire(value)
    if isinstance(value, (list, tuple)):
        return [_frozen(x) for x in value]
    if isinstance(value, (dict, MappingProxyType)):
        return {k: _frozen(v) for k, v in value.items()}
    return value


def _solve(model, basin, window, steps, cutoff, policy=None):
    attempts = []
    for step in steps:
        try:
            estimate = distribution(model, basin, window, step, policy)
        except OpenBound as error:
            attempts.append({"step_s": step, "reason": "open_continuous_bound", "detail": str(error)})
            return None, attempts
        except LanguageError as error:
            if error.code != "StepTooLong":
                raise
            attempts.append({"step_s": step, "reason": "stability_limit", "detail": error.message})
            if step == steps[-1]:
                return None, attempts
            continue
        if estimate["unavailable_reason"]:
            reason = estimate["unavailable_reason"]
        elif estimate["lower"] >= cutoff:
            reason = "lower_probability_reaches_limit"
        elif estimate["upper"] < cutoff:
            reason = "upper_probability_below_limit"
        elif estimate["ceiling_on_guaranteed"] < cutoff <= estimate["floor_on_possible"]:
            # No choice of nominal hourly means within the current numerical
            # enclosures could decide this under the same input allowances.
            reason = "input_bounds_prevent_decision"
        else:
            reason = "numerical_resolution_limit"
        attempts.append({"step_s": step, "reason": reason, "lower": estimate["lower"],
                         "upper": estimate["upper"], "maximum_radius_m3_s": max(estimate["errors"]),
                         "paths_sha256": raw_digest(encoded(estimate["paths"])),
                         "maximum_removable_width": estimate["maximum_removable_probability_width"],
                         "ceiling_on_guaranteed": estimate["ceiling_on_guaranteed"],
                         "floor_on_possible": estimate["floor_on_possible"]})
        if reason != "numerical_resolution_limit" or step == steps[-1]:
            return estimate, attempts


def _deadline(model, basin, window, slot, steps, cutoff, sent, policy=None):
    site, cycle, offset = slot
    issue = cycle + 3600 * offset
    if window["issue"] != issue:
        raise ValueError(f"{site} at {issue} has inconsistent issue time")
    stamps = (basin["available_at"], window["available_at"])
    margin = window["clock"]["minimum_margin_seconds"]
    late = any(t is not None and t > issue - margin for t in stamps)
    reason = window["abstention"]
    origin = basin["origin"]
    if origin["operator"] != "hourly_mean":
        reason = reason or "unsupported_observation_operator"
    scheduled = "schedule" in window["origin"].get("checkpoint", {})
    if origin["operations"] != "none" and not (scheduled and origin["operations"] == "known"):
        reason = reason or "unresolved_operating_boundary"
    late = late or bool(reason and reason.startswith("late_"))
    if late or any(t is None for t in stamps):
        reason = reason or "late_or_missing_input_clock"
    row = {"site": site, "cycle": cycle, "offset_hours": offset, "issue": issue,
           "forecast_start": issue, "threshold": basin["threshold"], "late_inputs": late,
           "hourly": (), "errors": (), "envelope": (), "projected_lead_h": None,
           "probability": None, "lower": None, "upper": None, "exceedance_probability": None}
    record = {"available_at": window["available_at"], "basin_available_at": basin["available_at"],
              "assistance": window["origin"].get("checkpoint", {}).get("assistance"),
              "operator": origin["operator"], "operations": origin["operations"],
              "margin_s": margin, "cutoff": cutoff, "clock": window["clock"],
              "inputs_sha256": raw_digest(encoded(_frozen(window))),
              "parameters_sha256": raw_digest(encoded(_frozen(basin)))}
    if "scenarios" in basin:
        if basin["threshold"] is None:
            row["regional_threshold_unavailable"] = True
            reason = "late_target_design" if "late_target_design" in basin["unavailable"] else "missing_physical_threshold"
        record["regional_inputs"] = {"unavailable": basin["unavailable"],
                                     "mode": origin["assistance_mode"],
                                     "checkpoint": window["origin"].get("checkpoint")}
        if "late_" in (reason or ""):
            row["late_inputs"] = True
    if reason:
        action = "defer" if offset == 5 else "abstain"
    else:
        try:
            prediction, attempts = _solve(model, basin, window, steps, cutoff, policy)
            record["integration"] = attempts
        except LanguageError as error:
            raise LanguageError(error.code, f"{site} at {issue}. {error.message}", error.span) from error
        except (ValueError, ArithmeticError) as error:
            raise ValueError(f"{site} at {issue}. {error}") from error
        if prediction is None or prediction["unavailable_reason"]:
            if prediction is not None:
                record["conditional_model_only"] = prediction
            action = "defer" if offset == 5 else "abstain"
            reason = attempts[-1]["reason"]
        else:
            row.update({k: prediction[k] for k in (
                "hourly", "errors", "envelope", "projected_lead_h", "probability", "lower", "upper",
                "exceedance_probability")})
            record.update(prediction)
            if prediction["lower"] >= cutoff:
                action, reason = "send", "lower_probability_reaches_limit"
            elif prediction["upper"] < cutoff:
                action, reason = "quiet", "upper_probability_below_limit"
            else:
                action = "defer" if offset == 5 else "abstain"
                reason = attempts[-1]["reason"]
    record["unsuppressed_reason"] = reason
    if sent:
        # Score the forecast on its own support without sending a duplicate.
        action, reason = "quiet", "already_issued_this_cycle"
    row.update(action=action, reason=reason)
    return row, record


def _issue(model, sites, cycles, basins, windows, steps, cutoff, journal, policy=None, *, campaign=None):
    reasons_for_refinement, last_step, resolved = Counter(), Counter(), 0
    rows, actions, reasons, examples = [], Counter(), Counter(), {}
    assistance, clocks, missing = Counter(), Counter(), Counter()
    digest = sha256()
    members = updates = 0
    maximum_error = Q(0)
    for cycle in cycles:
        sent, previous = set(), {}
        for offset in (5, 6):
            for site in sites:
                key = site, cycle, offset
                found, window = next(windows, (None, None))
                if key != found:
                    raise ValueError(f"Missing forecast slot {key}")
                size = len(window["members"]) * len(basins[site].get("scenarios", (None,)))
                updates += size * getattr(model, "stages", 1) * sum(21600 // step for step in steps)
                if updates > 40_000_000:
                    raise ValueError("The declared step and member roster exceed 40 million segment updates")
                row, details = _deadline(model, basins[site], window, key, steps, cutoff, site in sent, policy)
                if row["action"] == "send":
                    sent.add(site)
                if row["hourly"]:
                    attempts = details["integration"]
                    last_step[str(attempts[-1]["step_s"])] += 1
                    reasons_for_refinement.update(a["reason"] for a in attempts[:-1])
                    if len(attempts) > 1 and attempts[-1]["reason"] in {
                            "lower_probability_reaches_limit", "upper_probability_below_limit"}:
                        resolved += 1
                    assistance[details["assistance"]] += 1
                    clocks[window["clock"]["profile"]] += 1
                else:
                    missing[details["unsuppressed_reason"]] += 1
                actions[row["action"]] += 1
                reasons[row["reason"]] += 1
                if "paths" in details:
                    members += len(details["paths"])
                    maximum_error = max(maximum_error, *details["errors"])
                if campaign is not None:
                    details["archived_forecast"] = campaign.forecast(row, details)
                entry = _frozen({**row, **details, "previous": previous.get(site)})
                body = encoded(entry) + b"\n"
                previous[site] = raw_digest(body)
                digest.update(body)
                if journal is not None:
                    journal.write(body)
                if len(examples) < 12 and row["reason"] not in examples:
                    examples[row["reason"]] = _frozen({k: row[k] for k in (
                        "site", "cycle", "issue", "action", "probability")})
                rows.append(row)
    if next(windows, None) is not None:
        raise ValueError("Unexpected forecast after the final deadline")
    summary = {"deadlines": len(rows), "actions": dict(actions), "causes": dict(reasons),
               "refinements_by_cause": dict(reasons_for_refinement), "resolved_after_refining": resolved,
               "last_step_seconds": dict(last_step),
               "forecast_clocks": dict(clocks), "forecast_assistance": dict(assistance),
               "unavailable_forecasts": dict(missing),
               "first_by_cause": examples, "complete_member_paths": members,
               "maximum_hourly_numerical_radius_m3_s": wire(maximum_error) if members else None,
               "journal_sha256": "sha256:" + digest.hexdigest()}
    return rows, summary


def evaluate(module, study, asset, *, issue_only=False, issued=None, journal=None):
    from .forecast_sources import gauge_rules, issue_inputs, labels, paths

    require(study is module.declarations[-1], "Put the study after the physical source", study)
    optional = {m.get("name") for m in study["members"]} & {"operational", "gauge_bounds", "processes", "warning", "campaign"}
    props = fields(study, "assurance use reference sites first_cycle cycles step refinements minimum_lead "
                          "alert_probability expected_events setting basins weather events observations"
                          + "".join(" " + key for key in sorted(optional))
                          + (" flow_bounds" if any(m.get("name") == "flow_bounds" for m in study["members"]) else ""))
    use = _text(props["use"])
    from .forecast_process import REFERENCE, contract
    reference = REFERENCE if "processes" in props else "four-store-water-balance/v1"
    require(use.strip() and _text(props["reference"]) == reference,
            "Name the intended use and its balance contract "+reference, study)
    sites, cycles = _schedule(props)
    step, lead = _seconds(props["step"]), _seconds(props["minimum_lead"])
    levels = count(props["refinements"], 0, 6)
    require(3600 % step == 0 and step % (2**levels) == 0,
            "Each permitted step must contain integral seconds and divide an hour", props["step"])
    steps = tuple(step // 2**i for i in range(levels + 1))
    cutoff = literal(props["alert_probability"])
    require(props["alert_probability"].kind in {"number", "binary"}
            and type(cutoff) in (str, int) and 0 < Q(cutoff) <= 1,
            "Use a positive integer fraction at most one for alert_probability", props["alert_probability"])
    cutoff = Q(cutoff)
    expected = count(props["expected_events"], 1, 9999)
    setting = _text(props["setting"])
    require(setting in ("ungauged", "assisted"), "Declare gauge assistance", props["setting"])
    predictors, holdout, shares = paths(props, sites)
    rules = gauge_rules(props)
    warning = None
    if "warning" in props:
        from .forecast_warning import specification
        warning = specification(props["warning"], shares.clock if type(shares) is StormAllocation else LEGACY_CLOCK,
                                rules)
    if rules is not None:
        require(lead == rules.minimum_lead_s, "The paired archive uses its declared one-hour minimum lead",
                props["minimum_lead"])
        forecast_clock = shares.clock if type(shares) is StormAllocation else LEGACY_CLOCK
        require(rules.clock == forecast_clock, "The scoring clock must match the forecast archive policy", props["events"])
    require(not any(n.kind == "scientific" for n in module.declarations[:-1]),
            "Only the physical source may precede the forecast study", study)
    model = compile_model(module.source[:study.span.start])
    campaign = None
    if "campaign" in props:
        from .forecast_campaign import Campaign
        require("processes" in props and warning is not None and rules is not None and rules.source_declared,
                "Bind explicit model comparisons, gauge rules and the deadline census", study)
        from dataclasses import replace
        campaign = Campaign(model, props["campaign"], sites, cycles, setting, warning, lead, expected)
        model = replace(model, solver=campaign.spec["historical_solver"], initial_state=campaign.spec["initial_state"])
    basins, windows, originals, weather_digest = issue_inputs(
        asset, props, predictors, sites, cycles, setting == "ungauged", shares, model=model)
    from .forecast_bounds import policy as flow_policy

    policy = flow_policy(props, model, basins, cycles, originals, [*predictors.values(), *holdout.values()], asset)
    rows, forecasts = _issue(model, sites, cycles, basins, windows, steps, cutoff, journal, policy, campaign=campaign)
    summary = {"profile": PROFILE, "model_sha256": model.source_sha256,
               "program_sha256": module.source_sha256, "basins_sha256": originals[predictors["basins"]],
               "weather_sha256": weather_digest, "setting": setting, "allowed_steps_s": list(steps),
               "minimum_lead_s": lead, "probability_limit": wire(cutoff), **forecasts}
    summary["flow_bounds"] = (_frozen(policy) if policy is not None else {
        "scope": "conditional_model_only", "physical_discrepancy": "OPEN", "calibration": "OPEN"})
    if campaign is not None:
        summary["campaign"] = campaign.spec
    if warning is not None:
        summary["warning"] = warning
    if "partitions" in predictors:
        from .forecast_regional import configuration
        summary["regional"] = _frozen({
            **configuration(props["basins"])[1],
            "sites": {k: {"origin": b["origin"], "unavailable": b["unavailable"],
                          "threshold_m3_s": b["threshold"], "scenarios": b["scenarios"]} for k, b in basins.items()},
            "scope": "Declared finite alternatives with common conditional weather weights. "
                     "Network completeness, parameter support, closure error and original custody remain open."})
    if "processes" in props:
        summary["processes"] = contract(props["processes"], model)
        summary["processes"].update(eligibility_sha256=originals[predictors["eligibility"]],
                                     fixed_reference_applicable=False)
    if type(shares) is StormAllocation:
        summary.update(storm_allocation=shares.wire(), storm_allocation_sha256=shares.identity)
    review = {"profile": PROFILE, "use": use, "forecast": summary, "status": "INCONCLUSIVE",
              "issuance": "prediction_only" if issue_only else "same_run",
              "external_issue_time_established": False, "independent_holdout_established": False,
              "scope": "Conditional on submitted times, initial states, closures and piecewise constant forcing"}
    if "regional" in summary:
        review["scope"] = ("Conditional on surveyed thresholds, enrolled transfers, declared graph and clocks, "
                           "dated stock observations, bounded antecedents and end-of-slab channel impulses. "
                           "Assisted and ungauged issuance are separate. No empirical support follows from a pin.")
    if "masks" in predictors:
        review["scope"] += (" Masked gross precipitation, bounded phase partition, prescribed melt, "
                            "losses and issued end-of-hour channel volumes. Fixed tailwater scenarios "
                            "exclude stage reversals. Continuous contact across jumps remains open.")
    if issue_only:
        return review
    if issued is not None:
        prior = {**_base(module, REVIEW), **review, "issuance": "prediction_only",
                 "assets": originals,
                 "command": "study", "source_lines": {study["name"]: study.span.line}}
        require(type(issued) is dict and encoded(issued) == encoded(prior),
                "The prior forecast differs. Withheld measurements were not opened", study)
        review["issuance"] = "matched_prior_receipt"
    # Do not open the event roster or gauge labels until every site-cycle has
    # an immutable decision and any prior issue record matches in full.
    from .forecast_score import score
    events, observations, origin = labels(asset, props, holdout, sites, cycles, rules=rules)
    result = score(rows, events=events, observations=observations, minimum_lead=lead,
                   expected_events=expected, archive=origin, warning=warning, cutoff=cutoff, campaign=campaign,
                   **{k: asset(holdout[k], props[k]) for k in sorted(optional & {"operational", "gauge_bounds"})})
    review.update(scoring=result, status=result["status"])
    return review


def describe(result, name, fmt):
    summary = result["forecast"]
    actions = summary["actions"]
    lines = [result["use"], f'  {summary["deadlines"]} deadlines  {result["issuance"]}',
             "  " + "  ".join(f"{action} {actions.get(action, 0)}"
                              for action in ("send", "defer", "quiet", "abstain"))]
    if summary["refinements_by_cause"]:
        lines.append(f'  {summary["resolved_after_refining"]} decisions resolved after reducing the timestep.')
    for cause, n in summary["unavailable_forecasts"].items():
        lines.append(f"  No trajectory for {n} deadlines due to {cause}")
    for cause, n in summary["causes"].items():
        first = summary["first_by_cause"].get(cause)
        context = f'  first {first["site"]} at UTC epoch {first["issue"]}' if first else ""
        lines.append(f"  {n}  {cause}{context}")
    if "scoring" in result:
        score = result["scoring"]
        lines.append("  " + "  ".join(f"{key} {value}" for key, value in score["counts"].items()))
        lines.append(f'  Conditional warning tally  {score["strict_status"]}')
        timing = score["event_results"]
        if "warning_ledger" in score:
            census = score["warning_ledger"]
            capacity = census["useful_event_ceiling"]
            for label, key in (("Timing only", "timing"), ("With eligible predictions", "inputs")):
                certain = capacity[key+"_guaranteed"]["maximum_timely_warnings"]
                possible = capacity[key+"_possible"]["maximum_timely_warnings"]
                lines.append(f'  {label}  {certain} supported, {possible} possible with one send per cycle.')
            limited = census["restricted_policy"]
            lines.append(f'  Restricted rule  {limited["lower"]} to {limited["upper"]} '
                         f'with no outside or repeated alarms. Search {limited["status"]}.')
            lines.append("  The scheduled group comparison leaves independent field performance open.")
        else:
            lines.append(f'  At most {timing["upper_bound_from_lead_support"]} events have a supported lead, '
                         f'{timing["upper_bound_with_current_inputs"]} with an available trajectory.')
        gaps = score["hourly"]["discrepancy"]
        lines.append(f'  {gaps["outside_numerical"]} of {gaps["paired"]} observed means fall outside '
                     'the numerical bound on the ensemble mean.')
        lines.append(f'  {gaps["separated"]} of {gaps["with_measurement_bounds"]} bounded measurements '
                     'are disjoint from every modeled member and its input bounds.')
        for key in ("largest_numerical_gap", "largest_separation"):
            row = gaps[key]
            if row:
                stamp = (EPOCH + timedelta(seconds=row["issue"])).isoformat()
                lines.append(f'  {key}  {row["site"]}  {stamp} +{row["lead_h"]}h  '
                             f'{fmt(row["gap_m3_s"])} m³/s  observation line {row["observation_line"]}')
        reference = score.get("operational")
        if reference:
            lines.append(f'  Matched operational comparison complete  {reference["complete"]}')
    lines.append("  " + result["scope"])
    lines.append("  Input custody, prospective issuance and independent field qualification remain open.")
    return lines
