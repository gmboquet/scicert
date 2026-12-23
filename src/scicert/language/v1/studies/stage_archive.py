"""Read exposed historical stage tables without turning them into prospective forecasts."""

from bisect import bisect_left, bisect_right
import csv
from datetime import datetime, timezone
from fractions import Fraction as Q
from io import StringIO
import re

from scicert.campaign.scientific_provenance import is_pin
from scicert.core.codec import raw_digest

from ..ast import LanguageError
from ..physical_source import _text
from ..types import unit_info
from .balance import require
from .experiment import fields
from .inverse import number
from .workflow import literal


PROFILE = "stage-archive/1"
HEADERS = {
    "gauge": "station,time,available,stage_m",
    "parent": "issue,lead_h,observed_m,mean_m,p05_m,p95_m,persistence_m",
    "messages": ("issue,threshold,probability,observed_event,brier,first_observed_crossing,"
                 "lead_minutes_if_alert,already_above_threshold,future_observations"),
}
HEADERS["revised"] = HEADERS["parent"]
HORIZONS = (1800, 3600, 5400, 7200)
LAGS = (0, 3600, 10800, 21600)
EPOCH = datetime(1970, 1, 1, tzinfo=timezone.utc)
TIME = re.compile(r"(\d{4}-\d{2}-\d{2})[T ](\d{2}:\d{2}:\d{2})(?:\.(\d{1,9}))?(?:Z|\+00:00)")
DECIMAL = re.compile(r"[+-]?(?:[0-9]{1,24}(?:\.[0-9]{0,32})?|\.[0-9]{1,32})(?:[Ee][+-]?[0-9]{1,2})?")


def _stamp(text):
    match = TIME.fullmatch(text)
    require(match, "An explicit UTC timestamp with at most nine fractional digits is required")
    dt = datetime.fromisoformat(match[1] + "T" + match[2] + "+00:00")
    elapsed = dt - EPOCH
    return Q(elapsed.days * 86400 + elapsed.seconds) + Q(int((match[3] or "").ljust(9, "0")), 10**9)


def _value(text):
    require(DECIMAL.fullmatch(text), "Expected a bounded finite decimal in the historical table")
    return Q(text)


def _seconds(node):
    value = number(node, unit_info("s")[0])
    require(value.denominator == 1 and 0 < value <= 86400, "Use positive whole seconds up to one day", node)
    return int(value)


def _rows(role, node, asset):
    pair = fields(node, "file sha256")
    filename, expected = _text(pair["file"]), _text(pair["sha256"])
    require(filename.endswith(".csv") and is_pin(expected), "Pin each CSV original", node)
    content = asset(filename, node)
    require(raw_digest(content) == expected, f"{role} archive differs from its named original", node)
    reader = csv.reader(StringIO(content.decode("ascii"), newline=""), strict=True)
    require(next(reader, []) == HEADERS[role].split(","), f"Wrong {role} header", node)
    for line, row in enumerate(reader, 2):
        require(line == reader.line_num <= 200001 and len(row) == HEADERS[role].count(",")+1,
                f"Unexpected {role} record at line {line}", node)
        yield line, row


class Gauge:
    def __init__(self, rows, station):
        by_time = {}
        for line, (name, measured, received, level) in rows:
            if name != station:
                continue
            instant, ready = _stamp(measured), _stamp(received)
            require(instant <= ready and instant not in by_time,
                    f"Conflicting revision or noncausal availability at gauge line {line}")
            by_time[instant] = (instant, ready, _value(level), line)
        require(by_time, "No records for the enrolled station")
        self.times = sorted(by_time)
        self.by_time = by_time
        self.ready, self.prefix = [], []
        # Max measurement time among the observations already made available.
        for row in sorted(by_time.values(), key=lambda r: (r[1], r[0])):
            if not self.prefix or row[0] > self.prefix[-1][0]:
                self.ready.append(row[1])
                self.prefix.append(row)

    def at(self, cutoff, age):
        index = bisect_right(self.ready, cutoff) - 1
        if index < 0:
            return None
        point = self.prefix[index]
        return point if cutoff - point[0] <= age else None

    def target(self, instant, tolerance):
        pos = bisect_left(self.times, instant)
        candidates = self.times[max(0, pos-1):pos+1]
        best = min(candidates, key=lambda x: (abs(x-instant), x))
        return self.by_time[best] if abs(best-instant) <= tolerance else None

    def future(self, origin):
        i, j = bisect_right(self.times, origin), bisect_right(self.times, origin+7200)
        require(j-i <= 512, "The two-hour window exceeds the stage archive sample budget")
        return [self.by_time[t] for t in self.times[i:j]]


def _table(rows, clock, levels=None):
    table = {}
    for line, row in rows:
        at = _stamp(row[0])
        require(at in clock, f"Unscheduled issue at line {line}")
        if levels is None:
            lead = _value(row[1]) * 3600
            require(lead in HORIZONS, f"Unknown forecast horizon at line {line}")
            key = (int(at), int(lead))
            observed, mean, lo, hi, base = row[2:]
            item = {"reported": _value(observed) if observed else None, "mean": _value(mean),
                    "lo": _value(lo), "hi": _value(hi), "persistence": _value(base), "line": line}
            require(item["lo"] <= item["hi"], "Reversed stage prediction interval")
        else:
            key = (int(at), row[1])
            probability = _value(row[2])
            require(row[1] in levels and 0 <= probability <= 1, f"Invalid action probability at line {line}")
            require(row[3] in {"True", "False"} and row[7] in {"True", "False"}
                    and row[8].isdigit() and len(row[8]) <= 6, "Invalid outcome metadata")
            item = {"probability": probability, "reported_event": row[3] == "True",
                    "reported_start": _stamp(row[5]) if row[5] else None, "reported_above": row[7] == "True",
                    "reported_count": int(row[8]), "line": line}
        require(key not in table, f"Duplicate issue and target at line {line}")
        table[key] = item
    return table


def _plan(study):
    p = fields(study, "assurance evidence station first last cadence event_start event_end maximum_age "
               "target_tolerance warning danger decision_probability minimum_samples maximum_gap "
               "message_latency action_time file_tolerance timestamps revision_policy")
    dates = [_stamp(_text(p[x])) for x in ("first", "last", "event_start", "event_end")]
    require(all(x.denominator == 1 for x in dates), "Use whole seconds on the issue calendar", study)
    first, last, start, stop = map(int, dates)
    step = _seconds(p["cadence"])
    require(first <= start < stop <= last+step and (last-first) % step == 0
            and 1 <= (last-first)//step+1 <= 20000, "Invalid origin census or event subset", study)
    require(_text(p["timestamps"]) == "archive_available_proxy"
            and _text(p["revision_policy"]) == "first_retained_exposed",
            "This retrospective profile requires the original release convention", study)
    levels = {key: number(p[key], unit_info("m")[0]) for key in ("warning", "danger")}
    probability = literal(p["decision_probability"])
    minimum = literal(p["minimum_samples"])
    require(type(probability) is str and re.fullmatch(r"[0-9]{1,8}/[1-9][0-9]{0,7}", probability)
            and 0 < Q(probability) <= 1 and type(minimum) is int and 1 <= minimum <= 512
            and levels["warning"] < levels["danger"], "Invalid thresholds or sampling limits", study)
    plan = {"station": _text(p["station"]), "first": first, "last": last, "cadence": step,
            "start": start, "stop": stop, "levels": levels, "minimum_samples": minimum,
            "probability": Q(probability), "file_tolerance": number(p["file_tolerance"], unit_info("m")[0])}
    for key in ("maximum_age", "target_tolerance", "maximum_gap", "message_latency", "action_time"):
        plan[key] = _seconds(p[key])
    require(0 <= plan["file_tolerance"] <= Q(1, 1000000) and plan["target_tolerance"] < HORIZONS[0],
            "A decimal-file tolerance cannot excuse a physical mismatch", study)
    require(plan["maximum_age"] < 3600, "The dated one-hour secant needs distinct lag windows", study)
    return plan, fields(p["evidence"], "gauge parent revised messages")


def evaluate(module, study, asset):
    from .stage_exposure import summarize

    require(len(module.declarations) == 1, "Use one standalone historical stage study", study)
    try:
        plan, sources = _plan(study)
        clock = range(plan["first"], plan["last"]+1, plan["cadence"])
        times = set(clock)
        gauge = Gauge(_rows("gauge", sources["gauge"], asset), plan["station"])
        parent = _table(_rows("parent", sources["parent"], asset), times)
        revised = _table(_rows("revised", sources["revised"], asset), times)
        messages = _table(_rows("messages", sources["messages"], asset), times, plan["levels"])
        return summarize(plan, clock, gauge, parent, revised, messages)
    except (UnicodeError, csv.Error, ValueError, OverflowError, ZeroDivisionError) as exc:
        raise LanguageError("STAGE_ARCHIVE", f"Invalid original or schedule: {exc}", study.span) from exc
