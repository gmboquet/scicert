"""Check original-byte structural discrepancy transfer on a selected path."""

from fractions import Fraction

from ..core.budget import Budget
from ..core.codec import canonical, decode, raw_digest
from ..core.errors import require
from ..numerics.rational import format_q, rational
from .geolean_handoff_common import LIMITS, fields, original_reader, verify_source_index

REQUEST = "geolean-validation-discrepancy-transfer/1"
REPORT = "geolean-validation-discrepancy-transfer-result/1"
PROFILE = "validation-discrepancy-transfer/v1"
_PREFIX = "DISCREPANCY_TRANSFER"
_AXES = ("x", "y", "time")
_CHANNELS = ("anchor", "location", "scale", "regime")
_QUANTITY_ROLES = ("original", "unit", "spatial_frame", "time_frame")


def _q(value, budget):
    return budget.fraction(rational(value, min(256, budget.limits.input_integer_bits)))


def _same(first, second, budget):
    return canonical(first, budget.limits) == canonical(second, budget.limits)


def _profile(value, material, budget):
    code = _PREFIX + "_SCOPE"
    fields(value, ("location", "scale", "regime"), code)
    location = fields(value["location"], _AXES, code)
    bounds = []
    for axis in _AXES:
        band = fields(location[axis], ("lower", "upper"), code)
        lower, upper = _q(band["lower"], budget), _q(band["upper"], budget)
        require(lower <= upper, code, axis)
        bounds.append((lower, upper))
    scale = fields(value["scale"], (*_AXES, "operator"), code)
    require(all(_q(scale[axis], budget) > 0 for axis in _AXES), code)
    material(scale["operator"])
    require(type(value["regime"]) is str and value["regime"], code)
    return bounds


def _reopen(entry, read, material, budget):
    original = material(entry["original"])
    evidence = material(entry["evidence"])
    require(original != evidence, _PREFIX + "_ROLE_ALIAS")
    return original, decode(read(original, budget.limits.bytes), budget.limits)


def _observations(request, read, material, budget):
    code = _PREFIX + "_OBSERVATION"
    rows = request["observations"]
    require(type(rows) is list and 0 < len(rows) <= budget.limits.objects, code)
    observed = []
    for entry in rows:
        fields(entry, ("scope", "original", "evidence"), code)
        bounds = _profile(entry["scope"], material, budget)
        _, original = _reopen(entry, read, material, budget)
        expected = {
            "format": "geolean-validation-observation-scope/1",
            "quantity": request["quantity"], "scope": entry["scope"], "evidence": entry["evidence"],
        }
        require(_same(original, expected, budget), code)
        observed.append((entry["scope"], bounds))
    return observed


def _covered(selected, bounds, observations):
    return any(
        profile["scale"] == selected["scale"] and profile["regime"] == selected["regime"]
        and all(lo <= start <= end <= hi for (lo, hi), (start, end) in zip(observed, bounds))
        for profile, observed in observations
    )


def _warrants(request, transitions, read, material, budget):
    code = _PREFIX + "_WARRANT"
    charges = fields(request["budget"], _CHANNELS, code)
    selected = fields(request["warrants"], _CHANNELS, code)
    used = set()
    total = Fraction(0)
    for channel, (kind, before, after) in zip(_CHANNELS, transitions):
        radius = _q(charges[channel], budget)
        require(radius >= 0, code, channel)
        entry = selected[channel]
        if kind is None:
            require(entry is None and radius == 0, code, channel)
            continue
        fields(entry, ("original", "evidence"), code)
        pin, original = _reopen(entry, read, material, budget)
        require(pin not in used, _PREFIX + "_ROLE_ALIAS", channel)
        used.add(pin)
        expected = {
            "format": "geolean-validation-discrepancy-warrant/1", "quantity": request["quantity"],
            "candidate": request["candidate"], "kind": kind, "from": before, "to": after,
            "radius": charges[channel], "evidence": entry["evidence"],
        }
        require(_same(original, expected, budget), code, channel)
        total = budget.fraction(total + radius)
    return total


def prepare_original_discrepancy_transfer(request_raw, report_raw, *, adopted_request_sha256, originals,
                                          restricted=(), budget=None):
    """Compute a conditional bound from one independently selected structural-discrepancy request."""
    budget = budget or Budget(LIMITS)
    limits = budget.limits
    require(type(request_raw) is bytes and type(report_raw) is bytes, _PREFIX + "_ORIGINALS")
    require(len(request_raw) + len(report_raw) <= limits.bytes, "BYTE_LIMIT")
    request_sha, report_sha = raw_digest(request_raw), raw_digest(report_raw)
    require(request_sha == adopted_request_sha256, _PREFIX + "_REQUEST_IDENTITY")
    blocked = frozenset(restricted)
    require(not blocked.intersection((request_sha, report_sha)), _PREFIX + "_RESTRICTED")
    read = original_reader(originals, blocked | {request_sha, report_sha}, prefix=_PREFIX)

    def material(reference):
        return verify_source_index(reference, read, budget, prefix=_PREFIX)

    code = _PREFIX + "_REQUEST"
    request = fields(decode(request_raw, limits), ("format", "candidate", "quantity", "anchor", "target",
                                                   "observations", "warrants", "budget", "tolerance"), code)
    require(request["format"] == REQUEST, code)
    material(request["candidate"])
    quantity = fields(request["quantity"], _QUANTITY_ROLES, code)
    for role in _QUANTITY_ROLES:
        material(quantity[role])
    tolerance = _q(request["tolerance"], budget)
    require(tolerance >= 0, _PREFIX + "_TOLERANCE")

    anchor, target = request["anchor"], request["target"]
    anchor_bounds = _profile(anchor, material, budget)
    target_bounds = _profile(target, material, budget)
    observations = _observations(request, read, material, budget)
    require(_covered(anchor, anchor_bounds, observations), _PREFIX + "_ANCHOR_COVERAGE")
    relocated = {**anchor, "location": target["location"]}
    rescaled = {**target, "regime": anchor["regime"]}
    location_kind, location = None, "same"
    if anchor["location"] != target["location"]:
        if _covered(relocated, target_bounds, observations):
            location_kind, location = "observed-location", "observed"
        else:
            location_kind, location = "extrapolation", "extrapolated"
    scale_changed = anchor["scale"] != target["scale"]
    regime_kind, regime = None, "same"
    if anchor["regime"] != target["regime"]:
        if _covered(target, target_bounds, observations):
            regime_kind, regime = "observed-regime", "observed"
        else:
            regime_kind, regime = "unobserved-regime", "unobserved"
    total = _warrants(request, (
        ("validated-anchor", anchor, anchor), (location_kind, anchor, relocated),
        ("changed-scale" if scale_changed else None, relocated, rescaled), (regime_kind, rescaled, target),
    ), read, material, budget)

    expected = {
        "format": REPORT, "request": {"sha256": request_sha, "bytes": len(request_raw)},
        "location": location, "scale_changed": scale_changed, "regime": regime,
        "upper": format_q(total), "conditional": "within-limit" if total <= tolerance else "unresolved",
    }
    require(_same(decode(report_raw, limits), expected, budget), _PREFIX + "_REPORT")
    return {
        "format": "scicert-discrepancy-transfer-preparation/1",
        "status": "OPEN",
        "request_sha256": request_sha, "report_sha256": report_sha,
        "outcome": expected,
        "registered_radii": request["budget"],
        "warrant_originals": request["warrants"],
        "native_kernel_checked": False,
        "empirical_qualification_established": False,
    }
