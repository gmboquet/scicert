"""Forecast-only ingress for the four-store GC040 schedule.

BASIN_FIELDS and FORCING_FIELDS are the exact, ordered ASCII CSV headers.
Each physical record occupies one line. Integers and reduced p/q fractions
are exact. Epoch times are whole UTC seconds, offsets 5 and 6 are hours.
Areas are m², discharges m³/s, all store depths m, rates s⁻¹, rain and PET
m/s. Each block specifies constant rates over [start, end).

A basin freezes one member roster (e.g. control=1 or a=1/3|b=2/3). List every
discharge donor for each selection stage as site@partition separated by |,
or - for none. Partitions identify connected catchments. The basin availability
covers all static operands, threshold, operator, operations and membership.
Each forcing record specifies one member and one temporal partition. Repeat
the same modeled issue-time opening, information cutoff and lineage on that
deadline's records. Omit unavailable partitions, never scheduled deadlines.

Use - for both consumer fields in archive mode and for unknown operator or
operations pins. Use hourly_mean, quarter_hour_point or unknown for the gauge
operator, known, none or unknown for operations, physical, regional or
local_discharge for threshold basis, and model_only, permitted_upstream or
local_discharge for checkpoint assistance. SHA-256 pins include the sha256:
prefix. A received profile requires both a consumer epoch and its receipt pin.

Archive availability is a publication proxy. A received clock additionally
declares consumer time and a receipt pin. Pins identify asserted originals.
This adapter cannot authenticate receipts, reconstruct the newest weather
versions, establish the donor graph, or demonstrate public warning delivery.
It accepts no discharge series, outcome labels, event subsets or file paths.
"""
from __future__ import annotations

import csv
import gzip
import zlib
from fractions import Fraction as Q
from hashlib import sha256
from io import BytesIO
import re

HOUR = 3600
MARGIN = 900
PARAMETERS = ("capacity", "direct_fraction", "drain", "fast_release",
              "base_release", "channel_release", "delivered_fraction")
STORES = ("soil", "fast", "groundwater", "channel")
STAGES = ("training_sites", "calibration_sites", "selection_sites")
BASIN_FIELDS = (
    "site", "partition", "area_m2", "threshold_m3_s", "capacity_m", "direct_fraction",
    "drain_per_s", "fast_release_per_s", "base_release_per_s", "channel_release_per_s",
    "delivered_fraction", "members", "available_at", *STAGES, "threshold_basis",
    "operator", "operator_sha256", "operations", "operations_sha256",
    "basin_sha256", "parameters_sha256", "partition_sha256", "threshold_sha256",
)
FORCING_FIELDS = (
    "site", "cycle", "issue_offset_hours", "member", "start", "end",
    "precipitation_m_s", "potential_evaporation_m_s", "weather_cycle",
    "data_version_time", "index_version_time", "clock_profile", "received_at",
    "receipt_sha256", "available_at", "recorded_data_sha256", "recorded_index_sha256",
    "recorded_object_evidence_sha256", "opening_at", "information_cut", "opening_available_at",
    "soil_m", "fast_m", "groundwater_m", "channel_m", "assistance", "opening_sha256",
    "soil_error_m", "fast_error_m", "groundwater_error_m", "channel_error_m",
    "precipitation_error_m_s", "potential_evaporation_error_m_s", "bounds_sha256",
)
LIMITATIONS = (
    "Declared lineage and publication clocks do not establish custody or most recent eligible versions.",
    "Forcing bands must bound instantaneous rates. Closure and parameter uncertainty are excluded.",
    "Partition membership, operator accuracy and independent forecast skill remain unestablished.",
)
_ID = re.compile(r"[A-Za-z0-9][A-Za-z0-9_.-]{0,63}")
_HASH = re.compile(r"sha256:[a-f0-9]{64}")
_NUMBER = re.compile(r"(?:0|[1-9][0-9]{0,63})(?:/[1-9][0-9]{0,63})?")


def _need(ok, reason):
    if not ok:
        raise ValueError(reason)


def _stamp(value):
    _need(re.fullmatch(r"0|[1-9][0-9]{0,11}", value) and int(value) <= 253402300799,
          "UTC epoch seconds required")
    return int(value)


def _quantity(value):
    _need(_NUMBER.fullmatch(value), "use a nonnegative integer or reduced fraction")
    result = Q(value)
    _need(str(result) == value, "noncanonical fraction")
    return result


def _pin(value):
    _need(_HASH.fullmatch(value), "expected sha256: followed by 64 lowercase hex digits")
    return value


def _identity(value):
    """Disallow aliases of a numeric station or case variants of an identifier."""
    return str(int(value)) if value.isdecimal() else value.casefold()


def _rows(raw, columns, limit):
    _need(type(raw) is bytes, "CSV input must be bytes")
    stream = BytesIO(raw)
    if raw.startswith(b"\x1f\x8b"):
        stream = gzip.GzipFile(fileobj=stream, mode="rb")
    line = 0
    try:
        while encoded := stream.readline(16385):
            line += 1
            _need(len(encoded) <= 16384 and line <= limit + 1, "CSV exceeds the measurement roster")
            text = encoded.decode("ascii").removesuffix("\n").removesuffix("\r")
            _need(text and all(32 <= ord(char) <= 126 for char in text), "invalid CSV characters")
            values = next(csv.reader([text], strict=True))
            if line == 1:
                _need(tuple(values) == columns, "wrong forecast columns or column order")
                continue
            _need(len(values) == len(columns), "wrong field count")
            yield dict(zip(columns, values, strict=True)), "sha256:" + sha256(encoded).hexdigest()
        _need(line, "missing header")
    except (OSError, EOFError, zlib.error, csv.Error, ValueError) as exc:
        raise ValueError(f"CSV line {line}: {exc}") from exc


def _pairs(text, separator, *, empty=False):
    result, seen = {}, set()
    if empty and text == "-":
        return result
    for token in text.split("|"):
        name, split, value = token.partition(separator)
        _need(split and _ID.fullmatch(name) and _identity(name) not in seen, "invalid or repeated identifier")
        seen.add(_identity(name))
        result[name] = value
    return result


def _basin(row, digest):
    site = row["site"]
    _need(_ID.fullmatch(row["partition"]), "missing connected-basin partition")
    area, threshold = _quantity(row["area_m2"]), _quantity(row["threshold_m3_s"])
    parameters = {name: _quantity(row[column])
                  for name, column in zip(PARAMETERS, BASIN_FIELDS[4:11], strict=True)}
    _need(area > 0 and threshold > 0 and parameters["capacity"] > 0, "nonpositive area, threshold or capacity")
    _need(parameters["direct_fraction"] <= 1 and parameters["delivered_fraction"] <= 1
          and all(parameters[k] > 0 for k in PARAMETERS[2:6]), "invalid catchment fractions or rates")
    weights = {key: _quantity(value) for key, value in _pairs(row["members"], "=").items()}
    _need(1 <= len(weights) <= 32 and min(weights.values()) > 0 and sum(weights.values()) == 1,
          "supply 1–32 distinct members with positive exact weights summing to one")
    _need(row["operator"] in ("hourly_mean", "quarter_hour_point", "unknown")
          and row["operations"] in ("known", "none", "unknown")
          and row["threshold_basis"] in ("physical", "regional", "local_discharge"),
          "declare operator, operations and threshold basis")
    origin = {key: row[key] for key in ("partition", "operator", "operations", "threshold_basis")}
    for key in ("operator", "operations"):
        pin = row[key + "_sha256"]
        if row[key] == "unknown":
            _need(pin == "-", f"unexpected {key} pin")
        else:
            _pin(pin)
        origin[key + "_sha256"] = pin
    for key in ("basin_sha256", "parameters_sha256", "partition_sha256", "threshold_sha256"):
        origin[key] = _pin(row[key])
    for key in STAGES:
        origin[key] = _pairs(row[key], "@", empty=True)
        _need(all(_ID.fullmatch(part) for part in origin[key].values()), "missing donor partition")
    origin.update(site=site, row_sha256=digest, operator_known=row["operator"] != "unknown",
                  limitations=LIMITATIONS)
    return dict(area=area, threshold=threshold, parameters=parameters, available_at=_stamp(row["available_at"]),
                origin=origin, weights=weights)


def _partitions(basins, ungauged):
    assignments = {_identity(site): _identity(basin["origin"]["partition"]) for site, basin in basins.items()}
    held = set(assignments.values())
    for site, basin in basins.items():
        origin = basin["origin"]
        overlaps = {}
        for stage in STAGES:
            donors = origin[stage]
            for donor, part in donors.items():
                group = _identity(part)
                _need(assignments.setdefault(_identity(donor), group) == group,
                      f"{donor}: conflicting basin partitions")
            overlaps[stage] = tuple(k for k, part in donors.items() if _identity(part) in held)
        origin.update(held_out_donors=overlaps, uses_connected_holdouts=any(overlaps.values()))
        _need(not ungauged or (not origin["uses_connected_holdouts"]
                               and origin["threshold_basis"] != "local_discharge"),
              f"{site}: ungauged inference excludes held-out and connected discharge information")


def _supports(cycle, offset):
    breaks = (5, 6, 9, 12) if offset == 5 else (6, 9, 12)
    return tuple((cycle + HOUR * a, cycle + HOUR * b) for a, b in zip(breaks, breaks[1:]))


def _opening(row, issue, basin, ungauged):
    state = {key: _quantity(row[key + "_m"]) for key in STORES}
    _need(state["soil"] <= basin["parameters"]["capacity"], "opening exceeds soil capacity")
    instant = _stamp(row["opening_at"])
    cut, available = _stamp(row["information_cut"]), _stamp(row["opening_available_at"])
    _need(instant == issue, "opening must describe the state at issue")
    assistance = row["assistance"]
    _need(assistance in ("model_only", "permitted_upstream", "local_discharge")
          and not (ungauged and assistance == "local_discharge"), "inadmissible gauge assistance")
    errors = {key: _quantity(row[key + "_error_m"]) for key in STORES}
    return state, dict(errors=errors, opening_at=instant, information_cut=cut, available_at=available,
                       assistance=assistance, opening_sha256=_pin(row["opening_sha256"]))


def _block(row, digest, cycle, support):
    start, end = support
    source = _stamp(row["weather_cycle"])
    _need(source == (cycle - 6 * HOUR if start == cycle + 5 * HOUR else cycle),
          "bridge requires the previous forecast cycle and both halves the current cycle")
    data, index = _stamp(row["data_version_time"]), _stamp(row["index_version_time"])
    available = _stamp(row["available_at"])
    profile = row["clock_profile"]
    _need(profile in ("archive", "received"), "declare archive or received availability")
    received = receipt = None
    if profile == "received":
        received, receipt = _stamp(row["received_at"]), _pin(row["receipt_sha256"])
    else:
        _need(row["received_at"] == row["receipt_sha256"] == "-", "archive clocks cannot assert receipt")
    origin = dict(row_sha256=digest, weather_cycle=source, data_version_time=data,
                  index_version_time=index, clock_profile=profile, received_at=received,
                  receipt_sha256=receipt, available_at=available)
    for key in ("recorded_data_sha256", "recorded_index_sha256", "recorded_object_evidence_sha256"):
        origin[key] = _pin(row[key])
    origin["bounds_sha256"] = _pin(row["bounds_sha256"])
    return dict(precipitation_error=_quantity(row["precipitation_error_m_s"]),
                evaporation_error=_quantity(row["potential_evaporation_error_m_s"]),
                start=start, end=end, duration=Q(end - start),
                precipitation=_quantity(row["precipitation_m_s"]),
                potential_evaporation=_quantity(row["potential_evaporation_m_s"]), origin=origin)


def _window(key, basin, entry, *, storm=None, policy_sha256=None):
    site, cycle, offset = key
    issue = cycle + HOUR * offset
    margin = MARGIN if storm is None else storm.clock.publication_reserve_s
    first, end = (6, 12) if storm is None else storm.clock.gfs_valid_hours
    cutoff = issue - margin
    supports = _supports(cycle, offset) if storm is None else storm.supports(cycle, offset)
    opening, checkpoint, profile, rows = entry or (None, {}, None, {})
    clock = dict(cycle=cycle, deadline=issue, issue_offset_hours=offset, profile=profile,
                 weather_margin_cutoff=cutoff, minimum_margin_seconds=margin,
                 weather_valid_start=cycle + first * HOUR, weather_valid_end=cycle + end * HOUR)
    if policy_sha256 is not None:
        clock.update(source_policy_sha256=policy_sha256, clock_basis=storm.clock.basis)
    limitations = LIMITATIONS
    if "scenarios" in basin:
        limitations = (LIMITATIONS[0],
                       "Pointwise forcing bounds and the frozen scenario mixture are conditional. "
                       "Closure error and parameters outside the roster remain open.", LIMITATIONS[2])
    origin = dict(site=site, limitations=limitations)
    result = dict(issue=issue, available_at=None, opening=None, members={}, clock=clock, origin=origin)
    if basin["available_at"] > cutoff:
        return dict(result, abstention="late_basin")
    if entry is None:
        return dict(result, abstention="missing_forecast")
    if checkpoint["available_at"] > cutoff or checkpoint["information_cut"] > cutoff:
        return dict(result, abstention="late_checkpoint")
    _need(checkpoint["information_cut"] <= checkpoint["available_at"], f"{key}: inverted checkpoint times")
    if basin["available_at"] > checkpoint["information_cut"]:
        return dict(result, abstention="opening_predates_basin")
    if len(rows) != len(basin["weights"]) * len(supports):
        return dict(result, abstention="incomplete_ensemble_or_lead")
    available = max(basin["available_at"], checkpoint["available_at"])
    for piece in rows.values():
        evidence = piece["origin"]
        if min(evidence["data_version_time"], evidence["index_version_time"]) < evidence["weather_cycle"]:
            return dict(result, abstention="before_weather_cycle")
        published = max(evidence["data_version_time"], evidence["index_version_time"])
        received = evidence["received_at"] if profile == "received" else published
        if max(published, received, evidence["available_at"]) > cutoff:
            return dict(result, abstention="late_forcing_or_receipt")
        _need(published <= received <= evidence["available_at"], f"{key}: inverted forcing times")
        available = max(available, evidence["available_at"])
    members = {name: dict(weight=weight, blocks=tuple(rows[name, support] for support in supports))
               for name, weight in basin["weights"].items()}
    clock.update(ready_at=available + margin, received_clock_declared=profile == "received")
    origin["checkpoint"] = checkpoint
    return dict(result, available_at=available, members=members, opening=opening, abstention=None)


def basins_from_bytes(sites: tuple[str, ...], cycles: tuple[int, ...], basin_bytes: bytes,
                      *, ungauged: bool) -> dict:
    """Keep both deadlines for the full ordered site × six-hour UTC cycle roster."""
    _need(type(ungauged) is bool and type(sites) is tuple and type(cycles) is tuple and sites and cycles,
          "declare a nonempty site and cycle roster and ungauged policy")
    _need(all(type(s) is str and _ID.fullmatch(s) for s in sites)
          and len({_identity(s) for s in sites}) == len(sites),
          "invalid or duplicate scheduled site")
    _need(all(type(t) is int and 0 <= t <= 253402257599 and t % (6 * HOUR) == 0 for t in cycles)
          and all(b - a == 6 * HOUR for a, b in zip(cycles, cycles[1:])),
          "supply every successive six-hour UTC cycle")
    _need(len(sites) * len(cycles) <= 100000, "too many scheduled gauge cycles")
    basins = {}
    for line, (row, digest) in enumerate(_rows(basin_bytes, BASIN_FIELDS, len(sites)), 2):
        try:
            site = row["site"]
            _need(site in sites and site not in basins, "unknown or duplicate basin")
            basins[site] = _basin(row, digest)
        except ValueError as exc:
            raise ValueError(f"basin CSV line {line}: {exc}") from exc
    _need(basins.keys() == set(sites), "missing scheduled basin")
    _partitions(basins, ungauged)
    return basins


def normalized_windows(sites, cycles, basins, forcing_bytes, ungauged):
    """Merge an ordered weather stream with all deadlines, including missing ones.

    Keep one ensemble in memory. Every gap in the input generates a decision.
    """
    order = {site: i for i, site in enumerate(sites)}
    scheduled = set(cycles)
    roster = ((site, cycle, offset) for cycle in cycles for offset in (5, 6) for site in sites)
    key, entry = next(roster), None
    limit = 5 * len(cycles) * sum(len(b["weights"]) for b in basins.values())
    for line, (row, digest) in enumerate(_rows(forcing_bytes, FORCING_FIELDS, limit), 2):
        try:
            site, cycle = row["site"], _stamp(row["cycle"])
            _need(site in basins and cycle in scheduled and row["issue_offset_hours"] in ("5", "6"),
                  "outside the forecast roster")
            offset = int(row["issue_offset_hours"])
            target = site, cycle, offset
            while target != key:
                _need((cycle, offset, order[site]) > (key[1], key[2], order[key[0]]),
                      "order forcing by cycle, offset, then declared site order")
                yield key, _window(key, basins[key[0]], entry)
                key, entry = next(roster), None
            basin = basins[site]
            member = row["member"]
            support = _stamp(row["start"]), _stamp(row["end"])
            _need(member in basin["weights"] and support in _supports(cycle, offset),
                  "undeclared member or invalid weather interval")
            state, checkpoint = _opening(row, cycle + HOUR * offset, basin, ungauged)
            profile = row["clock_profile"]
            shared = state, checkpoint, profile
            if entry is None:
                entry = (*shared, {})
            _need(entry[:3] == shared, "conflicting checkpoint or clock profile")
            parts = entry[3]
            _need((member, support) not in parts, "duplicate member and weather interval")
            parts[member, support] = _block(row, digest, cycle, support)
        except ValueError as exc:
            raise ValueError(f"forcing CSV line {line}: {exc}") from exc
    yield key, _window(key, basins[key[0]], entry)
    for key in roster:
        yield key, _window(key, basins[key[0]], None)
