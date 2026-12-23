"""Reconstruct GC040 labels and discharge support on the scorer side only.

Inputs are retained CAMELS-GB v2 hourly CSV gzip files, UK-Flow15 quarter-hour
NPZ files, issuance/data/sources.json and timing64/run/clocks.csv. The clock
table already includes the 15-minute publication reserve. No decision, forecast
values, events list or model parameters participate in this reconstruction.
"""
from array import array
from collections import Counter, deque
import csv
from datetime import datetime, timedelta, timezone
from decimal import Decimal, localcontext
from fractions import Fraction
import gzip
from hashlib import sha256
from io import BytesIO, StringIO
import json
import re
import sys
from zipfile import BadZipFile, ZIP_DEFLATED, ZIP_STORED, ZipFile
import zlib

from .forecast_policy import LEGACY_CLOCK, LEGACY_GAUGE

HOUR = 3600
QUARTER = 900
EPOCH = datetime(1970, 1, 1, tzinfo=timezone.utc)
START = datetime(1990, 10, 1, 9, tzinfo=timezone.utc)
ORIGIN = (START - EPOCH) // timedelta(seconds=1)
HIGH_FLAGS = set(LEGACY_GAUGE.high_flags)
CLOCK_FIELDS = "slot,cycle,f012_ready,f009_ready,by4,by5,by6,f009_screened,pair_by5"
EVENT_FIELDS = "group,site,onset,max_lead_hours,issue,first_high_sample,continuity_and_sampled_lead_ok"
OBSERVATION_FIELDS = "site,date,discharge_vol,discharge_flag"
_DECIMAL = re.compile(r"[+-]?(?:[0-9]{1,24}(?:\.[0-9]{0,24})?|\.[0-9]{1,24})(?:[Ee][+-]?[0-9]{1,2})?")
_DIGEST = re.compile(r"[a-f0-9]{64}")


def _year(year):
    return (datetime(year, 10, 1, 9, tzinfo=timezone.utc) - START) // timedelta(hours=1)


HOURS = _year(2022)
QUARTERS = 4 * HOURS


def _need(condition, message):
    if not condition:
        raise ValueError(message)


def _digest(raw):
    return "sha256:" + sha256(raw).hexdigest()


def _bytes(raw, maximum, name):
    _need(type(raw) is bytes and 0 < len(raw) <= maximum, f"{name}: missing or oversized source")


def _unique(pairs):
    result = dict(pairs)
    _need(len(result) == len(pairs), "Repeated station or metadata field")
    return result


def _invalid_number(value):
    raise ValueError("Nonfinite metadata number")


def _metadata(raw, sites):
    _bytes(raw, 1024 * 1024, "station metadata")
    try:
        data = json.loads(raw.decode("utf-8"), object_pairs_hook=_unique, parse_float=Decimal,
                          parse_constant=_invalid_number)
    except (RecursionError, ArithmeticError) as exc:
        raise ValueError("Invalid station metadata") from exc
    _need(type(data) is dict and data.keys() == set(sites), "Station metadata and site roster differ")
    for site, row in data.items():
        _need(type(row) is dict and all(type(row.get(key)) is str and _DIGEST.fullmatch(row[key])
              for key in ("archive_sha256", "source_sha256")), f"{site}: invalid quarter-hour source pins")
        _need(type(row.get("count")) is int and row["count"] == QUARTERS,
              f"{site}: quarter-hour count does not cover the registered grid")
        for key in ("threshold_mm_h", "estimated_boundary_m3_s"):
            value = row.get(key)
            _need(type(value) in (int, Decimal) and 0 < value and _DECIMAL.fullmatch(str(value)),
                  f"{site}: expected a positive finite {key}")
    return data


def _utc(value, where):
    _need(re.fullmatch(r"[0-9]{4}-[0-9]{2}-[0-9]{2}[T ][0-9]{2}:[0-9]{2}:[0-9]{2}"
                       r"(?:\.[0-9]{1,6})?(?:Z|\+00:00)", value), f"{where}: expected UTC time")
    return datetime.fromisoformat(value.replace("Z", "+00:00"))


def _clocks(raw, cycles, *, clock=LEGACY_CLOCK):
    _bytes(raw, 8 * 1024 * 1024, "archive clocks")
    reader = csv.reader(StringIO(raw.decode("utf-8"), newline=""), strict=True)
    header = CLOCK_FIELDS.split(",")
    _need(next(reader, None) == header, "Unexpected timing64 clock columns")
    clocks = {}
    for slot, cycle in enumerate(cycles):
        row = next(reader, None)
        where = f"Archive clock slot {slot}"
        _need(row is not None and len(row) == len(header) and reader.line_num == slot + 2,
              f"{where}: missing or malformed row")
        source = dict(zip(header, row, strict=True))
        base = EPOCH + timedelta(seconds=cycle)
        _need(source["slot"] == str(slot) and _utc(source["cycle"], where) == base,
              f"{where}: wrong cycle or order")
        ready = _utc(source["f012_ready"], where) if source["f012_ready"] else None
        _need(ready is None or ready >= base + timedelta(seconds=clock.publication_reserve_s),
              f"{where}: impossible readiness")
        record = {"slot": slot, "f012_ready": source["f012_ready"] or None}
        for offset in clock.readiness_hours:
            key = f"by{offset}"
            passed = ready is not None and ready <= base + timedelta(hours=offset)
            _need(source[key] == str(int(passed)), f"{where}: {key} contradicts f012_ready")
            record[key] = passed
        clocks[str(cycle)] = record
    _need(next(reader, None) is None, "Unexpected extra archive clock")
    return clocks


def _quarter_rates(raw, meta, site):
    """Read only the fixed one-dimensional little-endian int32 NumPy layout.

    Check ZIP member and NPY payload sizes before constructing the array.
    The header is matched as bytes. No dtype interpreter or pickle is used.
    """
    _bytes(raw, 8 * 1024 * 1024, f"{site} quarter-hour archive")
    _need(sha256(raw).hexdigest() == meta["archive_sha256"], f"{site}: quarter archive digest differs")
    maximum = QUARTERS * 4 + 4096
    try:
        with ZipFile(BytesIO(raw)) as archive:
            members = archive.infolist()
            _need(len(members) == 1, f"{site}: expected only litres_per_s.npy")
            entry = members[0]
            _need(entry.orig_filename == "litres_per_s.npy" and not entry.flag_bits & 1
                  and entry.compress_type in (ZIP_STORED, ZIP_DEFLATED)
                  and QUARTERS * 4 < entry.file_size <= maximum,
                  f"{site}: wrong NPZ member, encoding or length")
            with archive.open(entry) as stream:
                data = stream.read(maximum + 1)
            _need(len(data) == entry.file_size, f"{site}: truncated quarter array")
    except (BadZipFile, EOFError, OSError, zlib.error, NotImplementedError) as exc:
        raise ValueError(f"{site}: invalid quarter archive") from exc
    _need(data[:6] == b"\x93NUMPY" and data[6:8] in (b"\x01\x00", b"\x02\x00", b"\x03\x00"),
          f"{site}: unsupported NumPy array")
    start = 10 if data[6] == 1 else 12
    end = start + int.from_bytes(data[8:start], "little")
    _need(end <= 4096 and len(data) == end + QUARTERS * 4, f"{site}: invalid quarter payload length")
    shape = re.fullmatch(rb"\{ *'descr' *: *'<i4' *, *'fortran_order' *: *False *, *"
                         rb"'shape' *: *\(([0-9]{1,8}),\) *,? *\} *\n", data[start:end])
    _need(shape and int(shape[1]) == QUARTERS, f"{site}: expected one little-endian int32 rate series")
    rates = array("i")
    _need(rates.itemsize == 4, "Quarter-hour reader requires a 32-bit integer array")
    rates.frombytes(memoryview(data)[end:])
    if sys.byteorder != "little":
        rates.byteswap()
    _need(min(rates) >= -1, f"{site}: invalid negative quarter rate")
    if "missing" in meta:
        _need(type(meta["missing"]) is int and rates.count(-1) == meta["missing"],
              f"{site}: missing quarter count differs")
    return rates


def _lines(stream, site):
    total = 0
    while True:
        line = stream.readline(8193)
        if not line:
            break
        total += len(line)
        _need(len(line) <= 8192 and total <= 96 * 1024 * 1024, f"{site}: oversized hourly CSV")
        yield line.decode("utf-8")


def _measure(text, site, index):
    if text in ("", "NaN", "nan", "NA"):
        return None
    _need(_DECIMAL.fullmatch(text), f"{site} hour {index}: malformed discharge")
    value = Decimal(text)
    return value if value >= 0 else None


def _percentile(samples, meta, site, *, rules=LEGACY_GAUGE):
    _need(len(samples) >= 2, f"{site}: insufficient eligible reference pairs")
    samples.sort()
    denominator = rules.percentile.denominator
    index, fraction = divmod(rules.percentile.numerator * (len(samples) - 1), denominator)
    # Keep the previous published decimal representation and comparison for archived v1 receipts.
    if not rules.source_declared:
        with localcontext() as context:
            context.prec = 320
            level = samples[index] + (samples[index + 1] - samples[index]) * fraction / denominator
            tolerance = rules.metadata_tolerance_mm_h
            cutoff = Decimal(tolerance.numerator) / Decimal(tolerance.denominator)
            _need(abs(level - Decimal(meta["threshold_mm_h"])) < cutoff,
                  f"{site}: pre-2004 threshold differs from station metadata")
        return level
    low, high = Fraction(samples[index]), Fraction(samples[index + 1])
    exact = low + (high - low) * Fraction(fraction, denominator)
    _need(abs(exact - Fraction(meta["threshold_mm_h"])) < rules.metadata_tolerance_mm_h,
          f"{site}: source-declared calibration threshold differs from station metadata")
    return exact


def hourly_rows(raw, site):
    """Decode one bounded hourly archive, retaining row numbers and raw quality."""
    _bytes(raw, 32 * 1024 * 1024, f"{site} hourly archive")
    count = 0
    try:
        with gzip.GzipFile(fileobj=BytesIO(raw), mode="rb") as stream:
            reader = csv.reader(_lines(stream, site), strict=True)
            header = next(reader, [])
            names = ("date", "discharge_spec", "discharge_vol", "discharge_flag")
            _need(set(names) <= set(header) and len(set(header)) == len(header),
                  f"{site}: missing or ambiguous hourly columns")
            date, specific, volume, quality = map(header.index, names)
            for tick, row in enumerate(reader):
                _need(tick < HOURS and reader.line_num == tick + 2 and len(row) == len(header),
                      f"{site} hour {tick}: malformed or extra record")
                when = datetime.fromisoformat(row[date])
                if when.tzinfo is None:
                    when = when.replace(tzinfo=timezone.utc)
                _need(when == START + timedelta(hours=tick), f"{site} hour {tick}: grid differs")
                flag = row[quality]
                _need(len(flag) <= 32 and flag.strip() == flag and all(c.isprintable() for c in flag),
                      f"{site} hour {tick}: malformed quality flag")
                count += 1
                yield tick, _measure(row[specific], site, tick), row[volume], flag
    except (OSError, EOFError, zlib.error, csv.Error, UnicodeError) as exc:
        raise ValueError(f"{site}: invalid hourly gzip or CSV") from exc
    _need(count == HOURS, f"{site}: incomplete hourly grid")


def _hourly(raw, site, meta, first, last, observations, *, rules=LEGACY_GAUGE):
    """Read the full clock, retaining only reference groups and scheduled hourly means."""
    epochs = rules.calibration_start, rules.calibration_end, rules.evaluation_start
    _need(all(ORIGIN <= stamp < ORIGIN + HOURS * HOUR and (stamp - ORIGIN) % HOUR == 0 for stamp in epochs),
          f"{site}: declared calibration and evaluation must lie on native hourly labels")
    train_start, train_end, evaluation = ((stamp - ORIGIN) // HOUR for stamp in epochs)
    pairing, separation = rules.calibration_pair_hours, rules.event_separation_hours
    training, prior_day, history = [], deque(maxlen=pairing), deque(maxlen=separation)
    groups, previous, level = [], None, None
    training_count = paired = 0
    for tick, value, volume, flag in hourly_rows(raw, site):
        instant = ORIGIN + tick * HOUR
        if first <= instant <= last:
            flow = _measure(volume, site, tick)
            eligible = flow is not None and flag in rules.measurement_flags
            observations.writerow((site, instant, format(flow, "f") if eligible else "", flag))
            paired += int(eligible)
        clean = value is not None and flag in rules.quiet_flags
        calibrates = value is not None and flag in rules.calibration_flags
        if tick < train_end:
            if tick >= train_start + pairing and calibrates and prior_day[0]:
                training.append(value)
            prior_day.append(calibrates)
            continue
        if tick == train_end:
            level = _percentile(training, meta, site, rules=rules)
            training_count = len(training)
            training.clear()
        high = value is not None and flag in rules.high_flags and value >= level
        if high:
            if tick >= evaluation and (previous is None or tick - previous > separation):
                cap = rules.clock.cycle_hours if previous is None else min(rules.clock.cycle_hours, tick - previous - separation)
                missing = [i - separation for i, available in enumerate(history) if not available]
                groups.append(dict(onset=instant, tick=tick, cap=cap, prior_unknown_offsets_h=missing))
            previous = tick
        # 006/009 establish a high when above the cutoff. Below it, they
        # cannot certify quiet history, even if volume remains scoreable.
        history.append(clean or high)
    _need(level is not None, f"{site}: incomplete hourly grid")
    return groups, dict(hourly_sha256=_digest(raw), training_eligible_pairs=training_count,
                        threshold_mm_h=str(level), eligible_volumes=paired)


def _sample_support(rates, boundary, onset, issue, *, rules=LEGACY_GAUGE):
    """Evaluate the declared continuity and lead on the native UK-Flow15 point clock."""
    hours = HOUR // QUARTER
    start = ORIGIN - (hours - 1) * QUARTER
    end = (onset - start) // QUARTER
    now = (issue - start) // QUARTER
    search = rules.high_search_hours * hours
    prior_count = rules.prior_clean_hours * hours
    minimum = rules.minimum_lead_s // QUARTER
    _need(minimum <= end - now <= search and now >= prior_count - 1 and end < len(rates), "Invalid quarter-hour support")
    first = next((i for i in range(end - search, end + 1) if rates[i] >= boundary), None)
    prior = rates[now - prior_count + 1:now + 1]
    reasons = []
    if first is None:
        reasons.append("no_high_sample")
    elif first - now < minimum:
        reasons.append("under_60_minutes")
    if -1 in prior:
        reasons.append("prior_gap")
    if max(prior) >= boundary:
        reasons.append("prior_high")
    if first is not None and -1 in rates[now + 1:first + 1]:
        reasons.append("intervening_gap")
    support = dict(first_high_sample=None if first is None else start + first * QUARTER,
                   sampled_lead_minutes=None if first is None else (first - now) * (QUARTER // 60),
                   continuity_and_sampled_lead_ok=not reasons, reason="|".join(reasons) or "full_hour")
    if rules.source_declared:
        support.update(native_sample_index=first, searched_native_indices=[end - search, end],
                       confirmed_absence=first is None and -1 not in rates[end-search:end+1],
                       prior_native_indices=[now - prior_count + 1, now], gauge_rules_sha256=rules.identity)
    return support


def _events(site, groups, rates, boundary, clocks, writer, matches, cases, *, rules=LEGACY_GAUGE):
    counts = Counter(primary=0, rejected_cycle=0, outside_archive=0)
    for group in groups:
        onset, cap = group["onset"], group["cap"]
        clock_hours = rules.clock.cycle_hours
        nominal = (onset - HOUR) // (clock_hours * HOUR) * (clock_hours * HOUR)
        cycle = nominal - clock_hours * HOUR
        clock = clocks.get(str(cycle))
        if clock is None:
            counts["outside_archive"] += 1
            continue
        _need(1 <= (onset - nominal) // HOUR <= cap, f"{site}: nominal clock outside onset support")
        if not clock[f"by{clock_hours}"]:
            counts["rejected_cycle"] += 1
            continue
        key = f'{site}-{group["tick"]}'
        counts["primary"] += 1
        cases[key] = dict(site=site, nominal_cycle=cycle, **group)
        matched = False
        for lead in range(1, cap + 1):
            issue = onset - lead * HOUR
            offset = (issue // HOUR) % clock_hours or clock_hours
            if offset not in rules.clock.decision_hours:
                continue
            issue_cycle = issue - offset * HOUR
            candidate = clocks.get(str(issue_cycle))
            if candidate is None:
                continue
            _need(str(issue) not in matches, f"{site}: overlapping event supports")
            matched = True
            support = _sample_support(rates, boundary, onset, issue, rules=rules)
            eligible = candidate[f"by{offset}"]
            continuous = support["continuity_and_sampled_lead_ok"]
            matches[str(issue)] = dict(group=key, cycle=issue_cycle, issue=issue, offset_hours=offset,
                                       onset=onset, archive_eligible=eligible,
                                       timely_match=eligible and continuous, **support)
            first = support["first_high_sample"]
            writer.writerow((key, site, onset, cap, issue, "" if first is None else first,
                             "true" if continuous else "false"))
        if not matched:
            writer.writerow((key, site, onset, cap, "", "", "false"))
    return counts


def reconstruct(sites, cycles, hourly, quarters, metadata_raw, clocks_raw, *, rules=LEGACY_GAUGE):
    """Return two scorer CSVs and JSON-safe provenance. Callbacks take one site ID."""
    _need(type(sites) in (list, tuple) and sites and len(sites) <= 128
          and all(type(s) is str and re.fullmatch(r"[A-Za-z0-9_.-]{1,64}", s) for s in sites)
          and len(sites) == len(set(sites)), "Invalid scorer site roster")
    cycle_width = rules.clock.cycle_hours * HOUR
    _need(type(cycles) in (list, tuple) and cycles and len(cycles) <= 100000
          and all(type(t) is int and t % cycle_width == 0 for t in cycles)
          and all(b - a == cycle_width for a, b in zip(cycles, cycles[1:])), "Invalid scorer cycle roster")
    start, end = rules.clock.gfs_valid_hours
    first, last = cycles[0] + start * HOUR, cycles[-1] + end * HOUR
    _need(ORIGIN <= first <= last < ORIGIN + HOURS * HOUR
          and len(sites) * len(cycles) <= 100000, "Forecast support exceeds the hourly archive")
    metadata = _metadata(metadata_raw, sites)
    try:
        clocks = _clocks(clocks_raw, cycles, clock=rules.clock)
    except csv.Error as exc:
        raise ValueError("Invalid timing64 clock CSV") from exc
    event_text, observation_text = StringIO(), StringIO()
    event_rows = csv.writer(event_text, lineterminator="\n")
    observation_rows = csv.writer(observation_text, lineterminator="\n")
    event_rows.writerow(EVENT_FIELDS.split(","))
    observation_rows.writerow(OBSERVATION_FIELDS.split(","))
    summaries, matches, cases, counts = {}, {}, {}, Counter()
    for site in sites:
        meta = metadata[site]
        groups, summary = _hourly(hourly(site), site, meta, first, last, observation_rows, rules=rules)
        rates = _quarter_rates(quarters(site), meta, site)
        conversion = Fraction(meta["estimated_boundary_m3_s"])
        minimum = -((-1000 * conversion.numerator) // conversion.denominator)
        summary.update(quarter_sha256="sha256:" + meta["archive_sha256"],
                       quarter_source_sha256="sha256:" + meta["source_sha256"],
                       estimated_boundary_m3_s=str(meta["estimated_boundary_m3_s"]),
                       quarter_minimum_high_l_s=minimum)
        matches[site] = {}
        site_counts = _events(site, groups, rates, minimum, clocks, event_rows, matches[site], cases, rules=rules)
        summary.update(site_counts)
        summaries[site] = summary
        counts.update(site_counts)
    events = event_text.getvalue().encode("utf-8")
    observations = observation_text.getvalue().encode("utf-8")
    timely = {offset: {m["group"] for table in matches.values() for m in table.values()
                       if m["offset_hours"] == offset and m["timely_match"]} for offset in (5, 6)}
    counts.update(sites=len(sites), cycles=len(cycles), deadlines=2 * len(sites) * len(cycles),
                  observation_rows=len(sites) * (1 + (last - first) // HOUR),
                  eligible_by5_cycles=sum(c["by5"] for c in clocks.values()),
                  eligible_by6_cycles=sum(c["by6"] for c in clocks.values()),
                  matches=sum(len(table) for table in matches.values()),
                  timely_by5=len(timely[5]), timely_by6=len(timely[6]),
                  timely_either=len(timely[5] | timely[6]))
    return events, observations, dict(
        format="scicert-gc040-archive-reference/1", metadata_sha256=_digest(metadata_raw),
        clocks_sha256=_digest(clocks_raw), events_sha256=_digest(events),
        observations_sha256=_digest(observations), counts=dict(counts),
        sites=summaries, clocks=clocks, matches=matches, cases=cases,
        **({"gauge_rules": rules.wire(), "gauge_rules_sha256": rules.identity,
            "hourly_rows": {"first_label_utc_s": ORIGIN, "step_s": HOUR, "first_csv_line": 2, "flow_unit": "m^3/s",
                            "availability": "held_score_only"},
            "quarter_samples": {"first_label_utc_s": ORIGIN - (HOUR // QUARTER - 1) * QUARTER,
                                "step_s": QUARTER, "source_unit": "L/s", "availability": "held_score_only"}}
           if rules.source_declared else {}),
        scope="Scorer-only historical reconstruction. Clock eligibility uses archive publication proxies. "
              "The sampled threshold is an estimated conversion. Source custody, independent adjudication, "
              "actual consumer receipts and public delivery remain separate evidence obligations.")
