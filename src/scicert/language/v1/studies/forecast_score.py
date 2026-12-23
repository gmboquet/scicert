"""GC040 retrospective scoring of already fixed deadline decisions.

The policy, model and optimizer are never called here. All reference data
enter after the two-deadline roster has been checked. Times are UTC epoch
seconds, flows are exact m³/s, and each hourly mean is labeled by its end.
"""
from collections import Counter, defaultdict
import csv
from datetime import datetime, timedelta, timezone
from fractions import Fraction as Q
from hashlib import sha256
from io import StringIO
import re

HOUR = 3600
WINDOW = 6 * HOUR
EVENT_HEADER = "group,site,onset,max_lead_hours,issue,first_high_sample,continuity_and_sampled_lead_ok"
OBSERVATION_HEADER = "site,date,discharge_vol,discharge_flag"
ELIGIBLE_FLAGS = {"000", "006", "009"}
SUPPRESSED = "already_issued_this_cycle"
EPOCH = datetime(1970, 1, 1, tzinfo=timezone.utc)


def _need(condition, message):
    if not condition:
        raise ValueError(message)


def _mean(total, count):
    return Q(total) / count if count else None


def _exact(value):
    if isinstance(value, Q):
        return f"{value.numerator}/{value.denominator}"
    if isinstance(value, dict):
        return {k: _exact(v) for k, v in value.items()}
    if isinstance(value, (list, tuple)):
        return [_exact(v) for v in value]
    return value


def _csv(raw, header, name, optional=()):
    _need(type(raw) is bytes, f"{name} must be CSV bytes")
    try:
        rows = csv.reader(StringIO(raw.decode("utf-8"), newline=""), strict=True)
        columns = header.split(",")
        actual = next(rows, None)
        _need(actual == columns or actual == columns + list(optional), f"{name} must begin with {header}")
        columns = actual
        for row in rows:
            where = f"{name} line {rows.line_num}"
            _need(len(row) == len(columns) and all(len(cell) <= 128 and cell == cell.strip()
                  and all(char.isprintable() for char in cell) for cell in row),
                  f"{where} has invalid fields")
            yield rows.line_num, where, row
    except (UnicodeDecodeError, csv.Error) as exc:
        raise ValueError(f"Invalid UTF-8 CSV in {name}") from exc


def _stamp(value, where, quantum=HOUR):
    if re.fullmatch(r"-?[0-9]{1,12}", value):
        t = int(value)
    else:
        _need(re.fullmatch(r"[0-9]{4}-[0-9]{2}-[0-9]{2}[T ][0-9]{2}:[0-9]{2}:[0-9]{2}(?:Z|\+00:00)", value),
              f"{where} needs a UTC timestamp or integer epoch seconds")
        try:
            t = (datetime.fromisoformat(value.replace("Z", "+00:00")) - EPOCH) // timedelta(seconds=1)
        except ValueError as exc:
            raise ValueError(f"{where} contains an invalid date") from exc
    _need(t % quantum == 0, f"{where} is off the {quantum}-second grid")
    return t


def _schedule(forecasts):
    """Keep both forecasts, including an already-issued second opportunity."""
    _need(type(forecasts) is list and forecasts, "Supply the complete nonempty forecast list")
    slots, scales, cycles = {}, {}, set()
    for i, row in enumerate(forecasts):
        where = f"Forecast index {i}"
        _need(type(row) is dict, f"{where} must be a record")
        site, issue = row.get("site"), row.get("issue")
        cycle, phase = row.get("cycle"), row.get("offset_hours")
        _need(type(site) is str and re.fullmatch(r"[A-Za-z0-9_.-]{1,64}", site),
              f"{where} needs a site identifier")
        _need(type(phase) is int and phase in (5, 6) and type(cycle) is int and cycle % HOUR == 0
              and type(issue) is int and issue == cycle + phase * HOUR
              and type(row.get("forecast_start")) is int and row["forecast_start"] == issue,
              f"{where} has an inconsistent issue or forecast clock")
        _need((site, issue) not in slots, f"{where} repeats a site and deadline")
        action, threshold = row.get("action"), row.get("threshold")
        _need(action in ("send", "quiet", "defer", "abstain") and not (phase == 6 and action == "defer"),
              f"{where} has an invalid action")
        _need(type(row.get("late_inputs")) is bool, f"{where} needs a late_inputs Boolean")
        unavailable = (threshold is None and row.get("regional_threshold_unavailable") is True
                       and row.get("reason") in ("missing_physical_threshold", "late_target_design")
                       and action in ("abstain", "defer") and row.get("hourly") == ())
        _need((unavailable or type(threshold) is Q and threshold > 0)
              and scales.setdefault(site, threshold) == threshold,
              f"{where} needs a fixed positive site threshold or an explicit unsupported regional policy")
        flows = row.get("hourly")
        _need(type(flows) is tuple and len(flows) in (0, 6) and all(type(x) is Q and x >= 0 for x in flows),
              f"{where} needs six nonnegative hourly means or an empty tuple")
        _need("probability" in row and (row["probability"] is None
              or type(row["probability"]) is Q and 0 <= row["probability"] <= 1),
              f"{where} needs a probability from zero to one or an unavailable value")
        exceed = row.get("exceedance_probability")
        _need(len(flows) == len(row["errors"]) == len(row["envelope"])
              and all(type(r) is Q and r >= 0 for r in row["errors"])
              and all(0 <= a <= x <= b for (a, b), x in zip(row["envelope"], flows, strict=True))
              and (bool(flows) == (row["probability"] is not None) == (exceed is not None))
              and (not flows or type(exceed) is Q and row["probability"] <= exceed <= 1)
              and (action != "send" or flows and not row["late_inputs"]),
              f"{where} has inconsistent uncertainty, probability or warning support")
        slots[site, issue] = i, row
        cycles.add(cycle)
    ordered = sorted(cycles)
    _need(all(b - a == WINDOW for a, b in zip(ordered, ordered[1:])),
          "Forecast cycles must be consecutive six-hour intervals")
    _need(len(slots) == 2 * len(scales) * len(cycles), "Missing site or offset in the forecast schedule")
    for site in scales:
        for cycle in cycles:
            _, early = slots[site, cycle + 5 * HOUR]
            index, final = slots[site, cycle + WINDOW]
            sent = early["action"] == "send"
            _need(early.get("reason") != SUPPRESSED and (final.get("reason") == SUPPRESSED) == sent
                  and (not sent or final["action"] == "quiet"),
                  f"Forecast index {index} violates the single-send rule for {site} at cycle {cycle}")
    return slots, scales


def _events(raw, slots, sites, expected):
    """Bind every primary group and all of its permitted scheduled match clocks."""
    cases, matches, identities = {}, {}, set()
    for line, where, row in _csv(raw, EVENT_HEADER, "events"):
        group, site, start, cap, clock, first, qualified = row
        _need(group and site in sites and cap in ("1", "2", "3", "4", "5", "6"),
              f"{where} needs a primary group, known site and a 1–6 hour lead cap")
        onset = _stamp(start, where)
        if group not in cases:
            _need((site, onset) not in identities, f"{where} repeats a physical onset under another group")
            identities.add((site, onset))
            cases[group] = dict(group=group, site=site, onset=onset, cap=int(cap), event_line=line,
                                outcome="missed", clocks=set())
        case = cases[group]
        _need((site, onset, int(cap)) == (case["site"], case["onset"], case["cap"]),
              f"{where} changes the identity or window of group {group}")
        if not clock:
            _need(not first and qualified == "false" and not case["clocks"],
                  f"{where} needs blank clocks and false for an unmatched group")
            case["clocks"].add(None)
            continue
        issue = _stamp(clock, where)
        key = site, issue
        _need(key in slots and key not in matches and HOUR <= onset - issue <= int(cap) * HOUR,
              f"{where} has an unknown, ambiguous or out-of-window issue")
        high = _stamp(first, where, 900) if first else None
        _need(high is None or onset - WINDOW <= high <= onset, f"{where} has an out-of-window high sample")
        _need(qualified in ("true", "false") and (qualified != "true" or high is not None and high > issue),
              f"{where} has inconsistent sampled support")
        _need(case.setdefault("first_high_sample", high) == high,
              f"{where} changes the first high sample for group {group}")
        matches[key] = group, high, qualified == "true", line
        case["clocks"].add(issue)
    _need(len(cases) == expected, f"Expected {expected} distinct primary groups, received {len(cases)}")
    for case in cases.values():
        clocks = {case["onset"] - i * HOUR for i in range(1, case["cap"] + 1)}
        required = {issue for issue in clocks if (case["site"], issue) in slots}
        _need(case.pop("clocks") == (required or {None}),
              f"Events line {case['event_line']} does not account for every admissible issue")
    return cases, matches


def _references(raw, sites):
    references, bounds = {}, {}
    for line, where, row in _csv(raw, OBSERVATION_HEADER, "observations",
                                 ("error_m3_s", "calibration_sha256")):
        site, stamp, text, flag, *uncertainty = row
        key = site, _stamp(stamp, where)
        _need(site in sites and key not in references, f"{where} has an unknown site or repeated hour")
        value = None
        if text not in ("", "NaN", "nan", "NA"):
            _need(re.fullmatch(r"-?(?:[0-9]+(?:\.[0-9]+)?(?:[Ee][+-]?[0-9]{1,2})?|[0-9]+/[1-9][0-9]*)", text),
                  f"{where} has an invalid discharge_vol")
            q = Q(text)
            if q >= 0 and flag in ELIGIBLE_FLAGS:
                value = q
        if uncertainty and uncertainty != ["-", "-"]:
            radius, pin = uncertainty
            _need(re.fullmatch(r"[0-9]+(?:\.[0-9]+|/[1-9][0-9]*)?", radius)
                  and re.fullmatch(r"sha256:[a-f0-9]{64}", pin),
                  f"{where} needs an absolute discharge error and calibration evidence")
            bounds[key] = Q(radius), pin
        references[key] = value, line, flag
    return references, bounds


def _gauge_bounds(raw, sites, references, bounds):
    """Absolute calibrated error by observation endpoint. Missing is unknown."""
    header = "site,date,error_m3_s,calibration_sha256"
    for _, where, (site, stamp, radius, pin) in _csv(raw, header, "gauge bounds"):
        key = site, _stamp(stamp, where)
        _need(site in sites and key in references and references[key][0] is not None and key not in bounds,
              f"{where} needs a unique valid measured hour")
        _need(re.fullmatch(r"[0-9]+(?:\.[0-9]+|/[1-9][0-9]*)?", radius)
              and re.fullmatch(r"sha256:[a-f0-9]{64}", pin),
              f"{where} requires a nonnegative error and a calibration digest")
        bounds[key] = Q(radius), pin


class _Examples:
    def __init__(self):
        self.rows = {}

    def add(self, reason, **details):
        bucket = self.rows.setdefault(reason, {"count": 0, "examples": []})
        bucket["count"] += 1
        if len(bucket["examples"]) < 10:
            bucket["examples"].append(details)


def _warnings(slots, cases, matches, minimum_lead, examples, archive):
    counts = Counter(issues=len(slots) // 2, deadlines=len(slots), events=len(cases), alarms=0,
                     useful=0, short=0, outside=0, duplicates=0, missed=0, late_inputs=0,
                     blocked_late_deadlines=0, missing_sample=0, insufficient_sampled_lead=0, late_at_sample=0)
    actions = Counter(send=0, quiet=0, abstain=0, defer=0, already_issued_this_cycle=0)
    by_site = defaultdict(Counter)
    leads, sampled, projected = [], [], []
    for key in sorted(slots, key=lambda k: (k[1], k[0])):
        index, row = slots[key]
        action = row["action"]
        actions[action] += 1
        actions[SUPPRESSED] += row.get("reason") == SUPPRESSED
        if action != "send":
            counts["blocked_late_deadlines"] += row["late_inputs"]
            continue
        site, issue = key
        loc = dict(site=site, issue=issue, forecast_index=index)
        counts["alarms"] += 1
        ineligible = archive is not None and not archive["clocks"][str(row["cycle"])][f'by{row["offset_hours"]}']
        if row["late_inputs"] or ineligible:
            counts["late_inputs"] += 1
            examples.add("late_inputs", **loc)
        if key not in matches:
            outcome = "outside"
        else:
            group, high, continuous, line = matches[key]
            case = cases[group]
            lead = case["onset"] - issue
            sample_lead = None if high is None else high - issue
            loc.update(group=group, event_line=line, onset=case["onset"], lead_s=lead,
                       sampled_lead_s=sample_lead, continuity_and_sampled_lead_ok=continuous)
            if case["outcome"] != "missed":
                outcome = "duplicates"
            else:
                useful = (not ineligible and continuous and sample_lead is not None and sample_lead >= minimum_lead
                          and lead >= minimum_lead)
                outcome = "useful" if useful else "short"
                case["outcome"] = outcome
                if useful:
                    leads.append(lead)
                    sampled.append(sample_lead)
                    h = row["projected_lead_h"]
                    arrival = issue + h * HOUR if h is not None else None
                    if arrival is None:
                        examples.add("useful_without_projected_crossing", **loc)
                    else:
                        error = arrival - case["onset"]
                        projected.append(error)
                        if error:
                            examples.add("projected_onset_error", error_s=error, **loc)
                else:
                    counts["missing_sample"] += high is None
                    counts["insufficient_sampled_lead"] += sample_lead is not None and sample_lead < minimum_lead
                    counts["late_at_sample"] += sample_lead is not None and sample_lead <= 0
        counts[outcome] += 1
        by_site[site][outcome] += 1
        if outcome != "useful":
            examples.add(outcome, **loc)
    for case in cases.values():
        site = case["site"]
        by_site[site]["events"] += 1
        if case["outcome"] == "missed":
            counts["missed"] += 1
            by_site[site]["missed"] += 1
            examples.add("missed", group=case["group"], site=site, onset=case["onset"],
                         event_line=case["event_line"])
    _need(counts["useful"] + counts["short"] + counts["missed"] == len(cases)
          and sum(counts[k] for k in ("useful", "short", "outside", "duplicates")) == counts["alarms"],
          "The message and event ledgers do not reconcile")
    penalty = len(cases) - len(projected)
    loss = sum(min(WINDOW, abs(x)) for x in projected) + penalty * WINDOW
    timing = dict(minimum_lead_seconds=minimum_lead, useful_count=len(leads),
                  mean_lead_s=_mean(sum(leads), len(leads)), minimum_useful_lead_s=min(leads, default=None),
                  mean_sampled_lead_s=_mean(sum(sampled), len(sampled)),
                  minimum_useful_sampled_lead_s=min(sampled, default=None),
                  projected_count=len(projected), projected_early=sum(t < 0 for t in projected),
                  projected_late=sum(t > 0 for t in projected), projected_on_time=projected.count(0),
                  projected_mae_s=_mean(sum(map(abs, projected)), len(projected)),
                  projected_bias_s=_mean(sum(projected), len(projected)),
                  six_hour_penalties=penalty, onset_timing_loss_seconds=_mean(loss, len(cases)))
    return counts, actions, by_site, timing


def _opportunities(slots, cases, matches, minimum_lead, archive):
    """Necessary timing conditions for *any* policy, independent of predicted flow.

    Counting groups with at least one timely opportunity is an upper bound.
    It cannot imply a joint policy exists or that a forecaster knew the labels.
    """
    records = {name: dict(site=c["site"], onset=c["onset"], event_line=c["event_line"],
                          outcome=c["outcome"], opportunities=[]) for name, c in cases.items()}
    for (site, issue), (name, first, continuous, line) in sorted(matches.items()):
        index, row = slots[site, issue]
        lead = cases[name]["onset"] - issue
        sampled = first - issue if first is not None else None
        eligible = archive is None or archive["clocks"][str(row["cycle"])][f'by{row["offset_hours"]}']
        timely = eligible and continuous and sampled is not None and min(sampled, lead) >= minimum_lead
        records[name]["opportunities"].append(dict(
            issue=issue, forecast_index=index, label_line=line, lead_s=lead, first_sample_lead_s=sampled,
            sampled_support=continuous, archive_eligible=eligible if archive is not None else None,
            timely_opportunity=timely, forecast_available=bool(row["hourly"]),
            action=row["action"], reason=row["reason"], crossing_probability=row["probability"],
            probability_lower=row["lower"], probability_upper=row["upper"],
            projected_lead_h=row["projected_lead_h"]))
    reasons = Counter()
    clock_bound = available_bound = 0
    for case in records.values():
        admissible = [o for o in case["opportunities"] if o["timely_opportunity"]]
        available = [o for o in admissible if o["forecast_available"]]
        clock_bound += bool(admissible)
        available_bound += bool(available)
        if case["outcome"] == "useful":
            reason = "useful"
        elif not admissible:
            reason = "no_supported_lead"
        elif not available:
            reason = "no_eligible_trajectory"
        elif case["outcome"] == "short":
            reason = "warning_outside_useful_lead"
        else:
            reason = "decision_withheld_or_quiet"
        case["explanation"] = reason
        reasons[reason] += 1
    return dict(by_group=records, by_explanation=dict(reasons),
                upper_bound_from_lead_support=clock_bound,
                upper_bound_with_current_inputs=available_bound,
                scope="Necessary conditions under the supplied issue roster and sampled-lead evidence. "
                      "These bounds cannot establish that a successful policy exists.")


class _Brier:
    """Score the model and always-no-warning comparator on identical deadlines."""
    def __init__(self):
        self.scheduled = self.positive = self.paired = self.paired_positive = 0
        self.missing_probability = self.missing_label = 0
        self.loss = Q(0)
        self.bins = [[0, Q(0), 0] for _ in range(10)]

    def add(self, probability, label):
        self.scheduled += 1
        self.missing_probability += probability is None
        self.missing_label += label is None
        self.positive += label is True
        if probability is None or label is None:
            return
        self.paired += 1
        self.paired_positive += label
        self.loss += (probability - int(label)) ** 2
        bucket = self.bins[min(9, int(10 * probability))]
        bucket[0] += 1
        bucket[1] += probability
        bucket[2] += label

    def result(self):
        brier = _mean(self.loss, self.paired)
        baseline = _mean(self.paired_positive, self.paired)
        bins = [dict(lower=Q(i, 10), upper=Q(i + 1, 10), include_upper=i == 9,
                     count=n, positives=hits, mean_probability=_mean(total, n),
                     observed_fraction=_mean(hits, n))
                for i, (n, total, hits) in enumerate(self.bins) if n]
        return dict(scheduled=self.scheduled, paired=self.paired, complete=self.paired == self.scheduled,
                    missing_probability=self.missing_probability, unknown_label=self.missing_label,
                    known_positives=self.positive, paired_positives=self.paired_positive,
                    positives_missing_probability=self.positive - self.paired_positive,
                    paired_brier=brier, paired_always_no_warning_brier=baseline,
                    paired_skill_against_no_warning=1 - brier / baseline if baseline else None,
                    reliability=bins)


class _Hours:
    def __init__(self):
        self.scheduled = self.paired = self.missing_forecast = self.missing_observation = 0
        self.bias = self.absolute = Q(0)

    def add(self, p, q):
        self.scheduled += 1
        self.missing_forecast += p is None
        self.missing_observation += q is None
        if p is not None and q is not None:
            self.paired += 1
            error = p - q
            self.bias += error
            self.absolute += abs(error)

    def result(self):
        return dict(scheduled=self.scheduled, paired=self.paired,
                    missing_forecast=self.missing_forecast, missing_observation=self.missing_observation,
                    paired_bias_m3_s=_mean(self.bias, self.paired), paired_mae_m3_s=_mean(self.absolute, self.paired))


class _Peaks:
    def __init__(self):
        self.scheduled = self.paired = self.timing = 0
        self.absolute = Q(0)

    def add(self, predicted, actual):
        self.scheduled += 1
        if not predicted or None in actual:
            return
        self.paired += 1
        # max returns the first occurrence, including on equal-height plateaus.
        p = max(range(6), key=predicted.__getitem__)
        y = max(range(6), key=actual.__getitem__)
        self.absolute += abs(predicted[p] - actual[y])
        self.timing += abs(p - y)

    def result(self):
        return dict(scheduled=self.scheduled, paired_complete=self.paired,
                    paired_peak_mae_m3_s=_mean(self.absolute, self.paired),
                    paired_peak_timing_mae_h=_mean(self.timing, self.paired))


class _Discrepancy:
    """Two different questions. Can discretization explain the mean residual?
    Does the gauge interval miss even the hull of all supplied trajectories?
    """
    def __init__(self):
        self.paired = self.outside = self.bounded = self.separated = 0
        self.worst = self.widest = None
        self.site = defaultdict(Counter)

    def add(self, loc, row, lead, line, observed, bound):
        bucket = self.site[loc["site"]]
        self.paired += 1
        bucket["paired"] += 1
        p, radius = row["hourly"][lead - 1], row["errors"][lead - 1]
        lower, upper = row["envelope"][lead - 1]
        gap = abs(p - observed) - radius
        details = dict(**loc, lead_h=lead, observation_line=line, predicted_m3_s=p,
                       observed_m3_s=observed, numerical_radius_m3_s=radius,
                       envelope_m3_s=[lower, upper])
        if gap > 0:
            self.outside += 1
            bucket["outside_numerical"] += 1
            if self.worst is None or self.worst["gap_m3_s"] < gap:
                self.worst = dict(**details, gap_m3_s=gap)
        if bound is None:
            return
        self.bounded += 1
        bucket["with_measurement_bounds"] += 1
        error, calibration = bound
        separation = max(observed - error - upper, lower - observed - error)
        if separation > 0:
            self.separated += 1
            bucket["separated"] += 1
            if self.widest is None or self.widest["gap_m3_s"] < separation:
                self.widest = dict(**details, gap_m3_s=separation, measurement_error_m3_s=error,
                                   calibration_sha256=calibration)

    def result(self):
        return dict(paired=self.paired, outside_numerical=self.outside,
                    with_measurement_bounds=self.bounded, separated=self.separated,
                    largest_numerical_gap=self.worst, largest_separation=self.widest,
                    by_site={k: dict(v) for k, v in self.site.items()},
                    scope="Numerical bounds apply to the weighted model mean. Separation uses the "
                          "hull over members, declared input bands and bounded measurements. "
                          "A gap implicates the joint premises. Overlap does not establish feasibility.")


def _comparisons(slots, references, scales, matches, examples, bounds):
    discrepancy = _Discrepancy()
    total, peaks = _Hours(), _Peaks()
    by_site, by_phase, by_lead = defaultdict(_Hours), defaultdict(_Hours), defaultdict(_Hours)
    crest = defaultdict(_Peaks)
    threshold, onset, policy = _Brier(), _Brier(), _Brier()
    incomplete_positive = 0
    for key in sorted(slots, key=lambda k: (k[1], k[0])):
        i, row = slots[key]
        site, issue = key
        phase = row["offset_hours"]
        flows = row["hourly"]
        prob = row["probability"]
        loc = dict(site=site, issue=issue, forecast_index=i)
        if not flows:
            examples.add("missing_hourly_forecast", **loc)
        if prob is None:
            examples.add("missing_probability", **loc)
            if key in matches:
                examples.add("probability_missing_on_primary_window", event_line=matches[key][3], **loc)
        actual = []
        for lead in range(1, 7):
            end = issue + lead * HOUR
            q, line, flag = references.get((site, end), (None, None, None))
            p = flows[lead - 1] if flows else None
            if q is None:
                examples.add("missing_observation", observation_line=line, end=end, flag=flag, **loc)
            elif p is not None:
                discrepancy.add(loc, row, lead, line, q, bounds.get((site, end)))
            actual.append(q)
            for acc in (total, by_site[site], by_phase[phase], by_lead[lead]):
                acc.add(p, q)
        peaks.add(flows, actual)
        crest[site, phase].add(flows, actual)
        # Retain a separate count of known positives with incomplete hourly
        # support. They cannot silently become dry windows or paired negatives.
        high = None if scales[site] is None else any(q is not None and q >= scales[site] for q in actual)
        if high is None:
            examples.add("unavailable_physical_threshold", **loc)
        if None in actual and high:
            incomplete_positive += 1
            examples.add("incomplete_high_window", **loc)
        threshold.add(row["exceedance_probability"], high if None not in actual else None)
        onset.add(prob, key in matches)
        policy.add(Q(int(row["action"] == "send")), key in matches)

    complete = total.paired == total.scheduled
    site_scores = {}
    for site, acc in sorted(by_site.items()):
        result = acc.result()
        scaled = result["paired_mae_m3_s"] / scales[site] if acc.paired else None
        site_scores[site] = dict(**result, scale_m3_s=scales[site], paired_normalized_mae=scaled)
    normalized = (_mean(sum(item["paired_normalized_mae"] for item in site_scores.values()), len(site_scores))
                  if complete else None)
    hourly = dict(**total.result(), complete=complete, discrepancy=discrepancy.result(), by_site=site_scores,
                  by_phase={str(k): v.result() for k, v in sorted(by_phase.items())},
                  by_lead={str(k): v.result() for k, v in sorted(by_lead.items())},
                  normalization="Fixed positive site threshold, treated as the supplied training reference",
                  equal_site_normalized_mae=normalized)
    peak = dict(**peaks.result(), rule="earliest maximum of six complete hourly means",
                by_site_and_phase=[dict(site=site, phase=phase, **acc.result())
                                   for (site, phase), acc in sorted(crest.items())])
    probabilities = dict(
        scope="All scheduled deadlines including quiet and suppressed decisions. "
              "The onset proxy requires initial instantaneous flow below threshold. Exceedance does not. "
              "An hourly exceedance approximates a crossing. Primary onset additionally depends on "
              "retrospective event separation. The targets are distinct.",
        threshold_exceedance=dict(**threshold.result(), incomplete_windows_with_known_high=incomplete_positive),
        primary_onset_proxy=onset.result(),
        issued_action_against_primary_window=policy.result())
    return hourly, peak, probabilities


def score(forecasts, *, events: bytes, observations: bytes, minimum_lead: int, expected_events: int,
          operational: bytes | None = None, archive=None, gauge_bounds: bytes | None = None,
          warning=None, cutoff=None, campaign=None):
    """Score a fixed roster. Invalid rosters are errors, never smaller denominators.

    Events contain one match record for each scheduled issue within the
    admissible primary onset window. For a primary group with no such issue
    use one row with both sample clocks blank and a false continuity flag.
    Observations contain interval-end discharge_vol in m³/s and CAMELS-GB flags.
    """
    _need(type(minimum_lead) is int and 0 < minimum_lead <= WINDOW, "Invalid required warning lead in seconds")
    _need(type(expected_events) is int and expected_events > 0, "Declare the positive primary event count")
    slots, scales = _schedule(forecasts)
    cases, matches = _events(events, slots, scales, expected_events)
    references, bounds = _references(observations, scales)
    if gauge_bounds is not None:
        _gauge_bounds(gauge_bounds, scales, references, bounds)
    examples = _Examples()
    counts, actions, by_site, timing = _warnings(slots, cases, matches, minimum_lead, examples, archive)
    opportunities = _opportunities(slots, cases, matches, minimum_lead, archive)
    hourly, peaks, brier = _comparisons(slots, references, scales, matches, examples, bounds)
    bad = counts["outside"] + counts["duplicates"] + counts["short"]
    missed_useful = expected_events - counts["useful"]
    met = (counts["useful"] == counts["alarms"] == expected_events
           and not (bad or counts["missed"] or counts["late_inputs"]))
    loss = ([missed_useful + bad, bad, missed_useful, hourly["equal_site_normalized_mae"],
             timing["onset_timing_loss_seconds"]] if hourly["complete"] else None)
    result = dict(
        format="scicert-gc040-forecast-score/1", status="INCONCLUSIVE" if met else "REFUTED",
        strict_status="MET" if met else "FAILED", target_met_on_selected_roster=met,
        matches_historical_counts=(counts["issues"] == 30624 and expected_events == 64 and minimum_lead == HOUR),
        conditional=True, independent_qualification=False,
        scope="Conditional retrospective score of submitted site clocks, actions, labels and input availability. "
              "Input custody, actual message delivery, complete historical membership and field skill "
              "are not independently established.",
        events_sha256="sha256:" + sha256(events).hexdigest(),
        observations_sha256="sha256:" + sha256(observations).hexdigest(),
        counts=counts, actions=actions, event_results={"by_site": dict(sorted(by_site.items())), **opportunities},
        precision=_mean(counts["useful"], counts["alarms"]), recall=_mean(counts["useful"], expected_events),
        false_alarms=counts["outside"] + counts["duplicates"], nonuseful_alarms=bad,
        timing=timing, hourly=hourly, peaks=peaks, brier=brier,
        selection_loss=loss, diagnostics=examples.rows)
    if archive is not None:
        result["archive"] = {k: val for k, val in archive.items() if k != "clocks"}
        result["archive"]["admissible_deadlines_per_site"] = {
            k: sum(r[k] for r in archive["clocks"].values()) for k in ("by5", "by6")}
    if campaign is not None:
        result["archived_assessments"] = campaign.compare(slots,references,bounds)
    if warning is not None:
        from .forecast_warning import ledger
        _need(type(cutoff) is Q and 0 < cutoff <= 1, "The announced probability limit is required")
        census = ledger(slots, cases, matches, references, bounds, archive, warning, minimum_lead, cutoff, counts)
        result["warning_ledger"] = census
        result["instantaneous_issuance_target_met"] = met
        guaranteed = census["counts"].get("guaranteed", 0)
        possible = census["counts"].get("possible_only", 0) + guaranteed
        enough = guaranteed == expected_events
        possible_clean = possible == counts["alarms"] == expected_events
        result["target_met_on_selected_roster"] = met and enough
        result["useful_under_delivery_assumptions"] = {"supported": guaranteed, "possible": possible}
        if not result["target_met_on_selected_roster"] and (met or possible_clean):
            result["strict_status"] = "OPEN" if possible_clean else "FAILED"
            result["status"] = "INCONCLUSIVE" if possible_clean else "REFUTED"
            result["selection_loss"] = None
        result["event_results"]["scope_of_legacy_opportunities"] = (
            "Archive eligibility with observed sampled support at issuance. Use warning_ledger for "
            "lead alone, delivery uncertainty, cycle contention and eligible prediction limits.")
    if operational is not None:
        from .forecast_reference import compare
        result["operational"] = compare(slots, references, scales, operational)
    return _exact(result)
