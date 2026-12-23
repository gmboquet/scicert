"""Prepare original discovery evidence with separate search and claim scopes."""

from ..core.budget import Budget
from ..core.codec import canonical, decode, raw_digest
from ..core.errors import require
from ..numerics.rational import format_q, rational
from .geolean_handoff_common import LIMITS, fields, original_reader, verify_source_index
from .statistical_family_intake import check_dependent_risk_sources

_PREFIX = "DISCOVERY"
_ORIGINAL_ROLES = ("experiment", "candidate", "null", "alternative", "statistic",
                   "nuisance_class", "dependence", "calibration")
_CELL_ROLES = ("original", "event", "test")
_MODE_ROLES = {
    "expected": ("design", "simulator", "alternative_law"),
    "observed": ("measurement", "acquisition", "release"),
}
_ACQUIRED_ROLES = ("collector", "operator", "reviewer", "custody", "review", "measurement", "acquisition", "release")
_ENTITY_SCOPE = ("selection", "competing_class", "adequacy", "measurement", "prediction")
_ENTITY_ROLES = {"identified": ("entity", "discrimination"), "ambiguous": ("first", "second", "rival")}


def _kind(value, kinds, code):
    require(type(value) is dict and type(value.get("kind")) is str and value["kind"] in kinds, code)
    return value["kind"]


def _numeric(value, budget):
    return budget.fraction(rational(value, min(256, budget.limits.input_integer_bits)))


def _tick(value, code):
    require(type(value) is int and 0 <= value <= 2**63 - 1, code)
    return value


def _array(value, budget, code):
    require(type(value) is list and len(value) <= budget.limits.objects, code)
    budget.tick(len(value))
    return value


def _originals(record, roles, material):
    return {role: material(record[role]) for role in roles}


def _same(first, second, budget):
    return canonical(first, budget.limits) == canonical(second, budget.limits)


def _request(request, material, budget):
    code = "DISCOVERY_REQUEST"
    fields(request, ("format", "originals", "search_roster", "cells", "scope", "mode", "frozen_at", "alpha"), code)
    require(request["format"] == "geolean-discovery-request/1", code)
    fields(request["originals"], _ORIGINAL_ROLES, code)
    _originals(request["originals"], _ORIGINAL_ROLES, material)
    material(request["search_roster"])
    require(0 <= _numeric(request["alpha"], budget) <= 1, code)
    _tick(request["frozen_at"], code)

    cells = _array(request["cells"], budget, "DISCOVERY_ROSTER")
    registered = {}
    for cell in cells:
        fields(cell, (*_CELL_ROLES, "direction", "threshold"), "DISCOVERY_CELL")
        pins = _originals(cell, _CELL_ROLES, material)
        require(cell["direction"] in ("upper", "lower", "two_sided"), "DISCOVERY_CELL")
        _numeric(cell["threshold"], budget)
        require(pins["original"] not in registered, "DISCOVERY_ROSTER")
        registered[pins["original"]] = cell

    scope = request["scope"]
    kind = _kind(scope, ("local", "global"), "DISCOVERY_SCOPE")
    if kind == "local":
        fields(scope, ("kind", "cell"), "DISCOVERY_SCOPE")
        selected = material(scope["cell"])
        require(selected in registered, "DISCOVERY_SCOPE")
        cells = [registered[selected]]
    else:
        fields(scope, ("kind",), "DISCOVERY_SCOPE")
    require(cells, "DISCOVERY_ROSTER")

    mode = request["mode"]
    kind = _kind(mode, _MODE_ROLES, "DISCOVERY_MODE")
    roles = _MODE_ROLES[kind]
    timing = ("released_at",) if kind == "observed" else ()
    fields(mode, ("kind", *roles, *timing), "DISCOVERY_MODE")
    _originals(mode, roles, material)
    if timing:
        _tick(mode["released_at"], "DISCOVERY_MODE")
    return cells


def _run(run, request, cells, material, budget):
    code = "DISCOVERY_RUN"
    fields(run, ("selected", "original", "exposed", "first_open", "finished", "rows"), code)
    require(_same(run["selected"], request, budget), "DISCOVERY_SELECTION")
    require(_same(run["exposed"], request["mode"], budget), "DISCOVERY_EXPOSURE")
    material(run["original"])
    first = _tick(run["first_open"], code)
    finished = _tick(run["finished"], code)
    require(request["frozen_at"] < first <= finished, "DISCOVERY_CHRONOLOGY")
    if request["mode"]["kind"] == "observed":
        require(request["mode"]["released_at"] <= first, "DISCOVERY_CHRONOLOGY")

    rows = _array(run["rows"], budget, code)
    require(len(rows) == len(cells), "DISCOVERY_ROSTER")
    captures = set()
    crossed = False
    for row, cell in zip(rows, cells):
        fields(row, ("cell", "capture", "opened_at", "available_at", "disposition"), code)
        require(_same(row["cell"], cell, budget), "DISCOVERY_ROSTER")
        capture = material(row["capture"])
        require(capture not in captures, code)
        captures.add(capture)
        opened = _tick(row["opened_at"], code)
        available = _tick(row["available_at"], code)
        require(first <= opened <= available <= finished, "DISCOVERY_CHRONOLOGY")
        disposition = row["disposition"]
        kind = _kind(disposition, ("computed", "unavailable"), code)
        if kind == "computed":
            fields(disposition, ("kind", "output", "statistic"), code)
            material(disposition["output"])
            value = _numeric(disposition["statistic"], budget)
            threshold = _numeric(cell["threshold"], budget)
            direction = cell["direction"]
            if direction == "lower":
                crossing = value <= threshold
            elif direction == "two_sided":
                crossing = abs(value) >= threshold
            else:
                crossing = value >= threshold
            crossed = crossed or crossing
        else:
            fields(disposition, ("kind", "reason"), code)
            material(disposition["reason"])
    return rows, crossed


def _band(estimate, error, budget, code):
    center = _numeric(estimate, budget)
    radius = _numeric(error, budget)
    require(radius >= 0, code)
    lower = max(0, budget.fraction(center - radius))
    upper = min(1, budget.fraction(center + radius))
    require(lower <= upper, code)
    return lower, upper


def _origin(origin, mode, material, budget):
    code = "DISCOVERY_ORIGIN"
    require(mode["kind"] == "observed", "DISCOVERY_MODE")
    kind = _kind(origin, ("archive", "acquired"), code)
    if kind == "archive":
        return {"archive": material(fields(origin, ("kind", "archive"), code)["archive"])}
    fields(origin, ("kind", *_ACQUIRED_ROLES), code)
    pins = _originals(origin, _ACQUIRED_ROLES, material)
    require(len({pins["collector"], pins["operator"], pins["reviewer"]}) == 3, code)
    require(all(_same(origin[role], mode[role], budget) for role in _MODE_ROLES["observed"]), code)
    return pins


def _observed(result, request, rows, crossed, material, budget):
    code = "DISCOVERY_OBSERVED"
    fields(result, ("kind", "analysis", "origin", "estimates", "allocation", "tail_upper", "significant"), code)
    material(result["analysis"])
    origin_sources = _origin(result["origin"], request["mode"], material, budget)
    estimates = _array(result["estimates"], budget, code)
    require(len(estimates) == len(rows) and all(row["disposition"]["kind"] == "computed" for row in rows), code)
    upper_bounds = []
    for estimate, row in zip(estimates, rows):
        fields(estimate, ("row", "computation", "estimate", "numeric_error"), code)
        require(_same(estimate["row"], row, budget), code)
        material(estimate["computation"])
        _, upper = _band(estimate["estimate"], estimate["numeric_error"], budget, code)
        upper_bounds.append(upper)

    allocation = result["allocation"]
    total, _, _ = check_dependent_risk_sources(allocation, material, budget)
    require(_same(allocation["law"], request["originals"]["dependence"], budget)
            and _same(allocation["uses"], [row["cell"]["event"] for row in rows], budget), "DISCOVERY_ALLOCATION")
    upper = upper_bounds[0] if request["scope"]["kind"] == "local" else min(1, total)
    significant = upper <= _numeric(request["alpha"], budget) and crossed
    require(_numeric(result["tail_upper"], budget) == upper and result["significant"] is significant, code)
    return {
        "origin": result["origin"]["kind"], "origin_sources": origin_sources,
        "tail_upper": format_q(upper), "significant": significant,
    }


def _expected(result, request, material, budget):
    code = "DISCOVERY_EXPECTED"
    fields(result, ("kind", "computation", "estimate", "numeric_error", "band"), code)
    require(request["mode"]["kind"] == "expected", "DISCOVERY_MODE")
    material(result["computation"])
    band = fields(result["band"], ("lower", "upper"), code)
    lower, upper = _band(result["estimate"], result["numeric_error"], budget, code)
    require((_numeric(band["lower"], budget), _numeric(band["upper"], budget)) == (lower, upper), code)
    return {"detection_band": band}


def _entity(entity, result, request, material, budget):
    if entity is None:
        return None
    code = "DISCOVERY_ENTITY"
    require(result["kind"] == "observed", code)
    kind = _kind(entity, _ENTITY_ROLES, code)
    roles = _ENTITY_ROLES[kind]
    fields(entity, ("kind", "scope", *roles), code)
    scope = fields(entity["scope"], _ENTITY_SCOPE, code)
    scope_sources = _originals(scope, _ENTITY_SCOPE, material)
    pins = _originals(entity, roles, material)
    require(_same(scope["measurement"], request["mode"]["measurement"], budget), code)
    if kind == "identified":
        require(pins["discrimination"] != result["analysis"]["sha256"], code)
    else:
        require(pins["first"] != pins["second"], code)
    return {"kind": kind, "sources": pins, "scope_sources": scope_sources, "status": "PENDING_NATIVE_MEANING"}


def prepare_original_discovery(request_raw, packet_raw, *, adopted_request_sha256, originals, restricted=(), budget=None):
    """Resolve exact source identities and arithmetic on the selected discovery packet."""
    budget = budget or Budget(LIMITS)
    limits = budget.limits
    require(type(request_raw) is bytes and type(packet_raw) is bytes, "DISCOVERY_ORIGINALS")
    require(len(request_raw) + len(packet_raw) <= limits.bytes, "BYTE_LIMIT")
    request_pin, packet_pin = raw_digest(request_raw), raw_digest(packet_raw)
    require(request_pin == adopted_request_sha256, "DISCOVERY_REQUEST_IDENTITY")
    blocked = frozenset(restricted)
    require(not blocked.intersection((request_pin, packet_pin)), "DISCOVERY_RESTRICTED")
    read = original_reader(originals, blocked | {packet_pin}, prefix=_PREFIX)

    def material(reference):
        return verify_source_index(reference, read, budget, prefix=_PREFIX)

    request = decode(request_raw, limits)
    cells = _request(request, material, budget)
    packet = fields(decode(packet_raw, limits), ("format", "run", "result", "entity"), "DISCOVERY_PACKET")
    require(packet["format"] == "geolean-discovery-result/1", "DISCOVERY_PACKET")
    rows, crossed = _run(packet["run"], request, cells, material, budget)
    result = packet["result"]
    kind = _kind(result, ("observed", "expected", "unresolved"), "DISCOVERY_RESULT")
    if kind == "observed":
        summary = _observed(result, request, rows, crossed, material, budget)
    elif kind == "expected":
        summary = _expected(result, request, material, budget)
    else:
        reason = fields(result, ("kind", "reason"), "DISCOVERY_RESULT")["reason"]
        summary = {"reason_sha256": material(reason)}
    return {
        "format": "scicert-discovery-source-preparation/1",
        "status": "PENDING_NATIVE_MEANING" if kind != "unresolved" else "UNRESOLVED",
        "request_sha256": request_pin,
        "result_sha256": packet_pin,
        "scope": request["scope"]["kind"],
        "mode": request["mode"]["kind"],
        "profile": {"kind": kind, **summary},
        "retained_rows": len(rows),
        "entity": _entity(packet["entity"], result, request, material, budget),
        "independent_acquisition_established": False,
        "independent_confirmation_established": False,
    }
