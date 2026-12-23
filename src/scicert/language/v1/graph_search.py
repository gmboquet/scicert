"""Bounded set inversion and simultaneous signed instrument discrepancies.

Every search cell is closed. Neighbouring cells share their splitting face.
Counts describe evaluated boxes, never probability mass or posterior odds.
"""
from __future__ import annotations

from collections import deque
from fractions import Fraction as Q

from .ast import LanguageError
from .compiler import MAX_WIRE_BYTES, canonical, decode_json
from .exact_wire import format_rational as wire, parse_rational
from .graph_arithmetic import Box, FRACTION_BITS, MAX_BITS


MAX_VARIABLES = 12
MAX_MATCHES = 16
MAX_DEPTH = 32
MAX_TRIALS = 4096
_UNIT = Box(-1, 1)


class Exhausted(Exception):
    """A trial stopped on the host's cumulative work limit, with partial evidence."""

    def __init__(self, details):
        self.details = details
        super().__init__("The inverse search exhausted its execution budget")


def _require(ok, message):
    if not ok:
        raise LanguageError("GRAPH_SEARCH", message)


def _name(value):
    return type(value) is str and 0 < len(value) <= 512 and value.isprintable() and value.strip() == value


def _boxes(values, maximum):
    return (type(values) is dict and 1 <= len(values) <= maximum
            and all(_name(k) and type(v) is Box for k, v in values.items()))


def _effect(value):
    if type(value) is str:
        value = parse_rational(value)
    _require(type(value) in (int, Q) and max(value.numerator.bit_length(),
             value.denominator.bit_length()) <= MAX_BITS, "Supply a bounded exact signed effect or noise radius")
    return Q(value)


def _round(value, *, up):
    # Cut only after intersecting with [-1, 1]. An outer endpoint rounded
    # inward could exclude a feasible value. A sufficient interval rounded
    # outward could instead claim compatibility at an impossible value.
    if max(value.numerator.bit_length(), value.denominator.bit_length()) <= MAX_BITS:
        return value
    n, d = value.numerator << FRACTION_BITS, value.denominator
    return Q(-((-n) // d) if up else n // d, 1 << FRACTION_BITS)


def _strip(lo, hi, bias, *, inner):
    """Bound factors for lo <= bias * z <= hi under a signed sensitivity."""
    if lo > hi:
        return None
    if bias == 0:
        return _UNIT if lo <= 0 <= hi else None
    a, b = lo / bias, hi / bias
    if bias < 0:
        a, b = b, a
    a, b = max(_UNIT.lo, a), min(_UNIT.hi, b)
    if a > b:
        return None
    a, b = _round(a, up=inner), _round(b, up=not inner)
    return Box(a, b) if a <= b else None


def _wire(value):
    return value.wire() if value is not None else None


def _joint(a, b):
    return a.intersect(b) if a is not None and b is not None else None


def compare(predictions, measurements, effects, *, charge=None):
    """Compare one complete joint path with all its fit instruments.

    Measurement = prediction + bias * z + e, with one common z in [-1,1]
    per label and independently adjustable |e| <= noise per match. Outer
    overlap is necessary only. The sufficient test requires one common z
    per group that works for *every* prediction in the corresponding boxes,
    allowing the local errors to vary. No point inside a prediction box
    is presumed attainable by the dynamics.
    """
    _require(_boxes(predictions, MAX_MATCHES) and _boxes(measurements, MAX_MATCHES)
             and type(effects) is dict and predictions.keys() == measurements.keys() == effects.keys()
             and (charge is None or callable(charge)), "Supply the same one to sixteen instrument names")
    matches, groups, conflicts = {}, {}, []
    guaranteed = True
    for key in sorted(predictions):
        if charge is not None:
            charge(1)
        p, m, effect = predictions[key], measurements[key], effects[key]
        _require(type(effect) is dict and effect.keys() == {"shared", "bias", "noise"},
                 "Specify the common label, signed sensitivity and local error radius")
        group = effect["shared"]
        bias, noise = _effect(effect["bias"]), _effect(effect["noise"])
        _require(noise >= 0 and (_name(group) or group is None and bias == 0),
                 "Use nonnegative noise and name any common signed effect")

        # Necessary strip permits any prediction. For the sufficient strip
        # the smallest prediction must reach m.lo and the largest must fit m.hi.
        outer = _strip(m.lo - p.hi - noise, m.hi - p.lo + noise, bias, inner=False)
        inner = _strip(m.lo - p.lo - noise, m.hi - p.hi + noise, bias, inner=True)
        radius = noise + abs(bias)
        matches[key] = {
            "prediction_si": p.wire(), "measurement_si": m.wire(),
            "residual_si": (m - p).wire(), "admissible_si": (m + Box(-radius, radius)).wire(),
            "shared": group, "bias_si": wire(bias), "noise_si": wire(noise),
            "possible_factor": _wire(outer), "sufficient_factor": _wire(inner),
        }
        if outer is None:
            conflicts.append({"code": "DISJOINT_MATCH", "matches": [key], "shared": group,
                              "detail": "Even the full signed discrepancy and local error miss this measurement."})
        if inner is None:
            guaranteed = False
        if group is not None:
            keys, possible, sufficient = groups.get(group, ([], _UNIT, _UNIT))
            keys.append(key)
            groups[group] = keys, _joint(possible, outer), _joint(sufficient, inner)

    factors = {}
    for label in sorted(groups):
        keys, outer, inner = groups[label]
        if charge is not None:
            charge(len(keys))
        factors[label] = {"matches": keys, "possible": _wire(outer), "sufficient": _wire(inner)}
        if outer is None and all(matches[key]["possible_factor"] is not None for key in keys):
            conflicts.append({"code": "DISJOINT_SHARED_FACTOR", "matches": keys, "shared": label,
                              "detail": "The individual readings require incompatible values of the same factor."})
        if inner is None:
            guaranteed = False

    status = "EXCLUDED" if conflicts else "ENCLOSED" if guaranteed else "UNRESOLVED"
    reasons = sorted({c["code"] for c in conflicts})
    if status == "UNRESOLVED":
        reasons.append("POSSIBLE_OVERLAP_ONLY")
    return {"status": status, "matches": matches, "factors": factors, "contradictions": conflicts,
            "reasons": reasons, "joint_witness_established": False, "posterior_established": False}


def _bisect(bounds, domains):
    # Compare fractions of the original ranges, never dimensions in different
    # units. Lexical order breaks ties reproducibly across process restarts.
    widths = []
    for key, value in bounds.items():
        if value.lo != value.hi:
            base = domains[key]
            widths.append(((value.hi - value.lo) / (base.hi - base.lo), key))
    if not widths:
        return None, "POINT"
    for _, key in sorted(widths, key=lambda item: (-item[0], item[1])):
        lo, hi = bounds[key].lo, bounds[key].hi
        mid = (lo + hi) / 2
        # An outward-rounded midpoint can yield a child as large as its
        # parent. Never drop a thin slice or claim unsupported resolution.
        if max(mid.numerator.bit_length(), mid.denominator.bit_length()) > MAX_BITS:
            continue
        return (key, mid, {**bounds, key: Box(lo, mid)}, {**bounds, key: Box(mid, hi)}), None
    return None, "PRECISION_LIMIT"


def _bounds(values):
    return {k: box.wire() for k, box in values.items()}


def _extend(hull, bounds):
    for k, box in bounds.items():
        hull[k] = box if k not in hull else hull[k].hull(box)


def search(domains, *, depth, budget, trial):
    """Breadth-first branch and bound, with no hidden evaluations or fitted point.

    Each invocation gets a fresh dictionary of immutable SI boxes. EXCLUDED
    removes the cell, ENCLOSED retains it whole. A wide refusal or uncertain
    overlap may be narrowed within the same budget. An Exhausted exception
    stops dispatch and retains its partial result, the attempted cell and
    every unvisited sibling. Other exceptions remain caller errors.
    """
    _require(_boxes(domains, MAX_VARIABLES) and callable(trial)
             and type(depth) is int and 0 <= depth <= MAX_DEPTH
             and type(budget) is int and 0 <= budget <= MAX_TRIALS,
             "Select 1 to 12 continuous boxes, a depth up to 32 and up to 4096 trials")
    original = {k: domains[k] for k in sorted(domains)}
    pending = deque([("r", original)])
    trials, remaining, unvisited = [], [], []
    counts = {k: 0 for k in ("excluded", "enclosed", "unresolved", "refused", "interrupted", "split")}
    hull, compatible = {}, {}
    reasons = set()
    retained_bytes = 0

    def retain(cell, box, status, reason, index):
        leaf = {"cell": cell, "box": _bounds(box), "status": status, "reason": reason, "trial": index}
        remaining.append(leaf)
        _extend(hull, box)
        if status == "ENCLOSED":
            _extend(compatible, box)
        elif status == "UNVISITED":
            unvisited.append(leaf)
        if reason:
            reasons.add(reason)

    stop = None
    while pending and len(trials) < budget:
        cell, box = pending.popleft()
        level, index = len(cell) - 1, len(trials)
        try:
            data = trial(dict(box))
        except Exhausted as exc:
            status, data = "INTERRUPTED", exc.details
            stop = "RECORD_LIMIT" if data.get("reason") == "RECORD_LIMIT" else "WORK_LIMIT"
        else:
            status = data.get("status") if type(data) is dict else None
            _require(type(status) is str and status in ("EXCLUDED", "ENCLOSED", "UNRESOLVED", "REFUSED"),
                     "Every completed trial needs an explicit comparison or refusal status")
        _require(type(data) is dict, "Retain the trial result as a JSON object")
        # Own this invocation's details even if a caller reuses its result map.
        row = {"cell": cell, "parent": cell[:-1] or None, "depth": level, "box": _bounds(box),
               "status": status, "result": data, "split": None}
        raw = canonical(row)
        retained_bytes += len(raw)
        row = decode_json(raw)
        trials.append(row)
        split, reason = None, stop
        if status in ("UNRESOLVED", "REFUSED"):
            if level == depth:
                reason = "DEPTH_LIMIT"
            else:
                split, reason = _bisect(box, original)
        if split is not None:
            key, cut, left, right = split
            children = [cell + "0", cell + "1"]
            row["split"] = {"variable": key, "at": wire(cut), "children": children}
            pending.extend(((children[0], left), (children[1], right)))
            counts["split"] += 1
        else:
            counts[status.lower()] += 1
            if status != "EXCLUDED":
                retain(cell, box, status, reason, index)
        # The enclosing receipt owner reserves its own space for all models.
        # Bound buffering even for a standalone callback with oversized details.
        if stop or retained_bytes >= MAX_WIRE_BYTES:
            if pending and stop is None:
                stop = "RECORD_LIMIT"
            break

    if pending and stop is None:
        stop = "ATTEMPT_LIMIT"
    for cell, box in pending:
        retain(cell, box, "UNVISITED", stop, None)
    counts.update(attempts=len(trials), remaining=len(remaining), unvisited=len(unvisited))
    if counts["refused"]:
        reasons.add("REFUSED_CELL")
    empty, truncated = not remaining, stop is not None
    status = ("EMPTY" if empty else "TRUNCATED" if truncated else
              "UNRESOLVED" if counts["unresolved"] or counts["refused"] else "ENCLOSED")
    fixed = [k for k, b in original.items() if b.lo == b.hi]
    possible = [k for k, b in hull.items() if b.lo < b.hi]
    multiple = [k for k, b in compatible.items() if b.lo < b.hi]
    identification = ("EMPTY" if empty else "NONIDENTIFIABLE" if multiple else
                      "FIXED_BY_DOMAIN" if len(fixed) == len(original) else "UNRESOLVED")
    return {
        "format": "scicert-graph-search/1", "status": status,
        "domains": _bounds(original), "depth": depth, "budget": budget,
        "order": "breadth_first_relative_width_lexical_ties_lower_first",
        "trials": trials, "remaining": remaining, "unvisited": unvisited,
        "counts": counts, "empty": empty, "truncated": truncated, "stop": stop,
        "reasons": sorted(reasons), "outer_hull": _bounds(hull),
        "identifiability": {"status": identification, "fixed_by_domain": fixed,
                            "unseparated": possible, "multiple_compatible": multiple,
                            "point_identified": False},
        "prior_used": False, "posterior_established": False, "point_estimate": None,
    }
