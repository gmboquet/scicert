"""Evaluator-side measurement operator on independently admitted samples.

No asset lookup. The caller must establish custody before supplying samples.
Bounds describe native means or points. Averaging never fills a temporal gap.
"""
from __future__ import annotations

from copy import deepcopy
from fractions import Fraction
from itertools import islice

from scicert.core.errors import require
from .compiler import digest
from .measurement_clock import FORMAT, MAX_INTERVALS
from .studies.archive_support import Sample
from .types import unit_info

MAX_BITS = 8192


def _bounded(value):
    require(max(value.numerator.bit_length(), value.denominator.bit_length()) <= MAX_BITS,
            "MEASUREMENT_RESOURCE_LIMIT")
    return value


def native_support(clock):
    """Ordered half-open native intervals or one exact point, in UTC seconds."""
    start, end = clock["start_utc_s"], clock["stop_utc_s"]
    if clock["sampling"] == "instant":
        require(start == end and not clock["widths_s"], "MEASUREMENT_SUPPORT")
        return [(start, end)]
    require(clock["sampling"] == "mean" and 0 < len(clock["widths_s"]) <= MAX_INTERVALS,
            "MEASUREMENT_SUPPORT")
    spans = []
    for width in clock["widths_s"]:
        require(type(width) is int and width > 0, "MEASUREMENT_SUPPORT")
        spans.append((start, start + width))
        start += width
    require(start == end, "MEASUREMENT_SUPPORT")
    return spans


def project(row, samples, *, side, location, unit, cutoff):
    """Map either the physical trajectory or the already-transformed readings.

    This is a conditional calculation with exact rational endpoints, never a
    reader capability. A prediction carries no evidence of held performance.
    """
    require(row.get("operation") == "observe" and row.get("measurement", {}).get("format") == FORMAT
            and side in ("model", "reading") and type(cutoff) is int and 0 <= cutoff < 2**63,
            "MEASUREMENT_SELECTION")
    clock = row["measurement"]
    native = native_support(clock)
    issue = clock["issue_utc_s"]
    model = side == "model"
    require(clock["response"] in {"identity", "quadratic"} and clock["missing"] in {"open", "refuse"},
            "MEASUREMENT_SELECTION")
    require(cutoff == issue if model or clock["phase"] != "assessment" else cutoff >= issue,
            "MEASUREMENT_CUTOFF")
    dim, conversion = unit_info(unit)
    require(list(dim) == row["dimension"] and conversion == 1, "MEASUREMENT_DIMENSION")
    scale = _bounded(Fraction(clock["scale"])) if clock["response"] == "quadratic" else None
    require(scale is None or scale > 0, "MEASUREMENT_SCALE")
    receipt = {"format": "scicert-measurement-projection/1", "match": row["identity"],
               "sites": deepcopy(row["source_map"]["support"]),
               "side": side, "cutoff_utc_s": cutoff, "location": location, "unit": unit,
               "requested": [list(span) for span in native], "samples": [],
               "execution_authorized": False, "scientific_validity": False}

    def finish(reason=None, bounds=None):
        # No raw values or observations enter a missing-result record.
        status = ("CONDITIONAL" if reason is None else
                  "OPEN" if clock["missing"] == "open" else "REFUSED")
        body = {**receipt, "status": status, "reason": reason, "bounds": bounds}
        return {**body, "identity": digest(body)}

    # Refuse premature observation access before touching a lazy input.
    if not model and (cutoff < clock["available_utc_s"] or
                      clock["phase"] == "assessment" and cutoff <= issue):
        return finish("withheld_or_not_yet_available")
    presented = tuple(islice(samples, MAX_INTERVALS + 1))
    require(len(presented) <= MAX_INTERVALS, "MEASUREMENT_RESOURCE_LIMIT")
    wanted, seen = set(native), {}
    point = clock["sampling"] == "instant"
    previous_end = None
    for item in presented:
        require(type(item) is Sample and item.location == location and item.unit == unit
                and item.sampling == ("point" if point else "mean"), "MEASUREMENT_ORIGINAL")
        start, end = item.support.start, item.support.end
        require(previous_end is None or previous_end <= start, "MEASUREMENT_OVERLAP")
        require((start, end) not in seen and (start, end) in wanted, "MEASUREMENT_ALIGNMENT")
        previous_end = end
        seen[start, end] = item
    total = [Fraction(), Fraction()]
    duration = 1 if point else clock["stop_utc_s"] - clock["start_utc_s"]
    lag = clock["available_utc_s"] - clock["event_utc_s"]
    for start, end in native:
        item = seen.get((start, end))
        if item is None:
            receipt["missing_utc_s"] = [start, end]
            return finish("missing_sample")
        if item.availability is None or item.availability.latest > cutoff:
            return finish("receipt_not_established_by_cutoff")
        if not model:
            require(item.availability.earliest >= end + lag, "MEASUREMENT_LAG")
        if item.bounds is None:
            receipt["missing_utc_s"] = [start, end]
            return finish("missing_value")
        weight = Fraction(1) if point else Fraction(end - start, duration)
        for i, value in enumerate(item.bounds):
            value = _bounded(value)
            # Signed square is monotone, including intervals spanning zero.
            if model and scale is not None:
                value = _bounded(value * abs(value) / scale)
            total[i] = _bounded(total[i] + weight * value)
        receipt["samples"].append({"identity": item.identity, "support_utc_s": [start, end],
                                   "weight": str(weight)})
    return finish(bounds=list(map(str, total)))
