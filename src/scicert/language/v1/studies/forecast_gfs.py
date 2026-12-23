"""Read frozen basin GFS accumulations directly, with an independent state stream.

The retained forecast tables are derived from the GFS archive. Their version
times do not demonstrate local receipt. Each member disaggregates the same
accumulation into two constant-rate halves. No rainfall observation is used.
"""
from fractions import Fraction as Q
import re

from .forecast_data import HOUR, _need, _opening, _pin, _quantity, _rows, _stamp, _window
from .forecast_policy import LEGACY_CLOCK, StormAllocation
from .forecast_score import _stamp as utc

CHECKPOINT_FIELDS = (
    "site", "opening_at", "information_cut", "opening_available_at",
    "soil_m", "fast_m", "groundwater_m", "channel_m", "assistance", "opening_sha256",
    "soil_error_m", "fast_error_m", "groundwater_error_m", "channel_error_m",
    "potential_evaporation_m_s", "precipitation_error_m_s", "potential_evaporation_error_m_s",
    "bounds_sha256",
)


def _totals(sites, cycles, archives, *, clock=LEGACY_CLOCK, allow_site_gaps=False):
    columns = ("cycle", "index_modified", "data_modified", "issue", "end", "available", *sites)
    allowed = set(cycles) | {cycles[0] - clock.cycle_hours * HOUR}
    first, end = clock.gfs_valid_hours
    results = {}
    for path, raw in archives.items():
        for line, (row, pin) in enumerate(_rows(raw, columns, len(allowed)), 2):
            where = f"{path} line {line}"
            cycle = utc(row["cycle"], where)
            _need(cycle in allowed and cycle not in results and utc(row["issue"], where) == cycle + first * HOUR
                  and utc(row["end"], where) == cycle + end * HOUR, f"{where} invalid GFS interval")
            index, data = (utc(row[k], where, 1) if row[k] else None
                           for k in ("index_modified", "data_modified"))
            ready = None
            if None not in (data, index) and min(data, index) >= cycle:
                ready = max(data, index)
            admitted = ready is not None and ready + clock.publication_reserve_s <= cycle + first * HOUR
            _need(row["available"] == str(int(admitted)), f"{where} conflicts with the archive timestamps")
            rain = {}
            if admitted:
                for site in sites:
                    text = row[site]
                    if allow_site_gaps and text in ("-", ""):
                        continue
                    _need(re.fullmatch(r"[0-9]{1,10}(?:\.[0-9]{1,16})?(?:[eE][+-]?[0-9]{1,2})?", text),
                          f"{where} missing or invalid GFS accumulation for site {site}")
                    rain[site] = Q(text) / 1000
            results[cycle] = rain, dict(source=path, line=line, row_sha256=pin, weather_cycle=cycle,
                                         data_version_time=data, index_version_time=index,
                                         clock_profile="archive", available_at=ready)
    return results


def _interval(piece, site, support, member, portions, row, storm, policy_sha256):
    rain, origin = piece
    start, end = support
    fraction_per_second, source_interval = storm.hourly_fraction(start, end, origin["weather_cycle"], portions)
    rate = rain[site] * fraction_per_second
    if policy_sha256 is not None:
        origin = dict(origin, allocation_policy_sha256=policy_sha256, allocation_member=member,
                      allocation_source_interval=list(source_interval), fraction_per_second=str(fraction_per_second),
                      original_depth_m=str(rain[site]))
    return dict(start=start, end=end, duration=Q(end - start), precipitation=rate,
                precipitation_error=_quantity(row["precipitation_error_m_s"]),
                potential_evaporation=_quantity(row["potential_evaporation_m_s"]),
                evaporation_error=_quantity(row["potential_evaporation_error_m_s"]),
                origin=dict(origin, bounds_sha256=_pin(row["bounds_sha256"])))


def windows(sites, cycles, basins, archives, checkpoints, shares, ungauged, *, history=None):
    """Use only eligible versions. Gaps in either stream remain on the roster."""
    storm = shares if type(shares) is StormAllocation else StormAllocation.from_legacy(shares)
    clock = storm.clock
    members = {name for name, _ in storm.members}
    _need(all(set(b["weights"]) == members or (history is not None and not b["scenarios"]) for b in basins.values())
          and all(all(0 <= share <= 1 for share in values) and sum(values) == 1 for _, values in storm.members),
          "Declare a conservative storm allocation for every member at every basin")
    policy_sha256 = storm.identity if storm.source_declared else None
    weather = _totals(sites, cycles, archives, clock=clock, allow_site_gaps=history is not None)
    header = CHECKPOINT_FIELDS if history is None else history.forward_header
    data = iter(_rows(checkpoints, header, len(clock.decision_hours) * len(sites) * len(cycles)))
    item = next(data, None)
    order = {site: i for i, site in enumerate(sites)}
    for cycle in cycles:
        for offset in clock.decision_hours:
            issue = cycle + offset * HOUR
            for site in sites:
                key, basin = (site, cycle, offset), basins[site]
                empty = _window(key, basin, None, storm=storm, policy_sha256=policy_sha256)
                if item:
                    row, digest = item
                    target = row["site"]
                    _need(target in order, "Unknown station in forecast checkpoint")
                    when = _stamp(row["opening_at"]), order[target]
                    _need(when >= (issue, order[site]), "Order unique checkpoints by issue, then declared site")
                if item is None or when != (issue, order[site]):
                    reason = "missing_checkpoint" if history is None else "missing_forward_bounds"
                    yield key, dict(empty, abstention=reason)
                    continue
                item = next(data, None)
                if history is None:
                    state, checkpoint = _opening(row, issue, basin, ungauged)
                    checkpoint["row_sha256"] = digest
                else:
                    state = None
                    checkpoint, blocked = history.opening(site, issue, issue-clock.publication_reserve_s, row, digest)
                    if blocked:
                        yield key, dict(empty, abstention=blocked)
                        continue
                parts = {}
                reason = None
                for support in storm.supports(cycle, offset):
                    current_start = cycle + clock.gfs_valid_hours[0] * HOUR
                    source = cycle - clock.cycle_hours * HOUR if support[0] < current_start else cycle
                    piece = weather.get(source)
                    if piece is None or piece[1]["available_at"] is None:
                        reason = "missing_gfs_version"
                        break
                    if piece[1]["available_at"] > issue - clock.publication_reserve_s:
                        reason = "late_gfs_version"
                        break
                    # An archive table with an ineligible publication stores
                    # placeholders, even when that version would be visible
                    # by the next cycle. It cannot supply bridge rainfall.
                    if site not in piece[0]:
                        reason = "unavailable_gfs_accumulation"
                        break
                    for name, shares in storm.members:
                        parts[name, support] = _interval(piece, site, support, name, shares, row, storm, policy_sha256)
                if reason:
                    if history is not None:
                        empty["origin"]["checkpoint"] = checkpoint
                    yield key, dict(empty, abstention=reason)
                else:
                    yield key, _window(key, basin, (state, checkpoint, "archive", parts),
                                       storm=storm, policy_sha256=policy_sha256)
    _need(item is None, "Unexpected checkpoint beyond the deadline roster")
