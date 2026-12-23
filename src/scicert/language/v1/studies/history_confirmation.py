"""Test held ages against a frozen set of chronology constraints."""
import csv
from fractions import Fraction as Q
from io import StringIO

from scicert.core.codec import raw_digest
from ..exact_wire import parse_rational
from . import encoded
from .balance import require
from .history_order import ZERO, Band, solve
from .inverse import exact


def _restore(row):
    return Band(**{**row, **{k: None if row[k] is None else Q(row[k]) for k in ("lower", "upper")}})


def confirm(expected, supplied, read, study):
    require(encoded(expected) == encoded(supplied) and expected["possible"],
            "No unchanged feasible history receipt. Keep confirmation closed", study)
    raw = read(expected["confirmation_source"], study)
    try:
        lines = list(csv.reader(StringIO(raw.decode("utf-8"), newline=""), strict=True))
    except (UnicodeError, csv.Error) as exc:
        raise ValueError("Malformed held anchor table") from exc
    reserved = expected["reserved"]
    require(len(lines) == 1+len(reserved) and lines[0] == ["anchor", "event", "ancestry", "scale", "lower", "upper"],
            "Use the exact held anchor schedule", study)
    held = {}
    for line, cells in enumerate(lines[1:], 2):
        require(len(cells) == 6, "Wrong held anchor width", study)
        key, event, parents, scale, lo, hi = cells
        require(key in reserved and key not in held, "Missing or repeated anchor", study)
        plan = reserved[key]
        require(event == plan["event"] and parents.split("|") == plan["ancestry"] and scale == expected["scale"],
                "Anchor event, ancestry or scale changed", study)
        a, b = parse_rational(lo), parse_rational(hi)
        require(0 <= a <= b and all(max(x.numerator.bit_length(), x.denominator.bit_length()) <= 96 for x in (a, b)),
                "Invalid or oversized anchor interval", study)
        tol = Q(plan["tolerance"])
        held[key] = Band("anchor."+key, event, ZERO, a-tol, b+tol, "held", line)
    results = {}
    for key in expected["possible"]:
        fixed = expected["histories"][key]
        rows = [_restore(row) for row in fixed["constraints"]]
        # One assignment must satisfy all dates with the same shared offsets.
        joint = solve(expected["nodes"], rows + list(held.values()), {})
        results[key] = (dict(status="JOINTLY_COMPATIBLE", witness=joint["witness"]) if
                        joint["status"] == "POSSIBLE" else
                        dict(status="REFUTED", conflict=joint["conflict"]))
    status = "REFUTED" if all(r["status"] == "REFUTED" for r in results.values()) else "INCONCLUSIVE"
    return exact(dict(profile=expected["profile"], use=expected["use"], scale=expected["scale"],
                      status=status, confirmation=results, frozen_issue_sha256=raw_digest(encoded(expected)),
                      scope="A compatible assignment proves no unique history and does not update the fit."))
