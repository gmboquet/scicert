"""Typed, score-only views of original CAMELS-GB and UK-Flow15 archives."""

from fractions import Fraction
import re

from scicert.campaign.scientific_provenance import HELD, Source, is_pin
from scicert.core.errors import require

from .archive_support import OpenedArchive, Sample, Trace, Window
from .forecast_archive import HOUR, HOURS, ORIGIN, QUARTER, QUARTERS, _measure, _metadata, _quarter_rates, hourly_rows

FORMAT = "scicert-versioned-gauge-archive/1"
_UNIT = "m^3/s"
_SITE = re.compile(r"[A-Za-z0-9_.-]{1,64}")


def _open(reader, node, source):
    require(callable(reader) and is_pin(node) and type(source) is Source and source.role in HELD,
            "GAUGE_ARCHIVE_SCORE_CAPABILITY")
    raw, receipt = reader(node)
    require(receipt.get("phase") == "score" and receipt.get("node") == node and receipt.get("original") == source.original,
            "GAUGE_ARCHIVE_SCORE_RECEIPT")
    # The score phase establishes authorization to open. It asserts no forecast-time availability.
    return OpenedArchive(raw, source, None)


def _selection(site, start, stop, *, origin, width, length):
    require(type(site) is str and _SITE.fullmatch(site) and type(start) is int and type(stop) is int
            and origin <= start < stop <= origin + width * length
            and (start - origin) % width == (stop - origin) % width == 0 and (stop - start) // width <= 100000,
            "GAUGE_ARCHIVE_SELECTION")
    return (start - origin) // width, (stop - origin) // width


def camels_means(reader, *, node, source, site, first_label, end_label, label_role, clock_adoption, flow_flags):
    """Read exact station means under an explicitly selected label convention."""
    first, end = _selection(site, first_label, end_label, origin=ORIGIN, width=HOUR, length=HOURS)
    require(label_role in {"interval_end", "interval_start"} and is_pin(clock_adoption)
            and type(flow_flags) in (list, tuple) and bool(flow_flags)
            and all(type(flag) is str and bool(flag) and len(flag) <= 32 and flag.isprintable() for flag in flow_flags)
            and list(flow_flags) == sorted(set(flow_flags)), "GAUGE_ARCHIVE_MEAN_OPERATOR")
    opened = _open(reader, node, source)
    rows = []
    for tick, _, volume, flag in hourly_rows(opened.raw, site):
        if not first <= tick < end:
            continue
        epoch = ORIGIN + tick * HOUR
        start = epoch - HOUR if label_role == "interval_end" else epoch
        value = _measure(volume, site, tick)
        trace = Trace.record("camels_gb_v2_hourly_discharge", {
            "adapter": FORMAT, "original": opened.wire(), "site": site, "row": tick + 2, "column": "discharge_vol",
            "raw": volume, "raw_unit": _UNIT, "quality": flag, "accepted_flags": list(flow_flags),
            "native_label": epoch, "label_role": label_role, "clock_adoption_sha256": clock_adoption,
            "measurement_uncertainty": "open",
        })
        reason = "missing_discharge" if value is None else "quality_not_admitted" if flag not in flow_flags else None
        point = None if reason else (Fraction(value), Fraction(value))
        rows.append(Sample(Window(start, start + HOUR), site, _UNIT, "mean", point, None, trace, reason))
    return tuple(rows)


def uk_flow15_points(reader, *, node, source, metadata_node, metadata_source, site, sites, first_label, end_label):
    """Read original quarter-hour samples, keeping the missing sentinel explicit."""
    origin = ORIGIN - 3 * QUARTER
    first, end = _selection(site, first_label, end_label, origin=origin, width=QUARTER, length=QUARTERS)
    require(type(sites) in (list, tuple) and bool(sites) and site in sites and len(sites) <= 128
            and all(type(name) is str and _SITE.fullmatch(name) for name in sites)
            and len(set(sites)) == len(sites) and node != metadata_node, "GAUGE_ARCHIVE_STATION_ROSTER")
    metadata = _open(reader, metadata_node, metadata_source)
    typed = _metadata(metadata.raw, sites)[site]
    opened = _open(reader, node, source)
    rates = _quarter_rates(opened.raw, typed, site)
    rows = []
    for tick in range(first, end):
        raw = rates[tick]
        epoch = origin + tick * QUARTER
        trace = Trace.record("uk_flow15_point_litres_to_cubic_metres", {
            "adapter": FORMAT, "archive": opened.wire(), "metadata": metadata.wire(), "site": site,
            "npz_member": "litres_per_s.npy", "index": tick, "raw": raw, "raw_unit": "L/s",
            "declared_parent_sha256": "sha256:" + typed["source_sha256"],
            "scale": "1/1000", "measurement_uncertainty": "open",
        })
        point = None if raw == -1 else (Fraction(raw, 1000), Fraction(raw, 1000))
        rows.append(Sample(Window(epoch, epoch), site, _UNIT, "point", point, None, trace,
                           "missing_quarter_sample" if raw == -1 else None))
    return tuple(rows)
