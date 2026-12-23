"""Carry dated positive affine inventory enclosures through antecedent history."""

from fractions import Fraction as Q
from math import ceil
import re

from ..core.budget import Budget
from ..core.codec import digest
from ..core.errors import RESOURCE_CODES, VerificationError, require
from ..core.types import unit_type
from .positive_affine_box import positive_affine_box
from .rational import format_q as wire, rational as read


REQUEST = "scicert-antecedent-state-request/1"
SUBJECT = "scicert-antecedent-original-subject/1"
REPLAY = "scicert-antecedent-original-replay/1"
RESULT = "scicert-antecedent-state-result/1"
_PIN = re.compile(r"sha256:[a-f0-9]{64}")
_NAME = re.compile(r"[A-Za-z0-9_.-]{1,96}")
_INVERSE_TIME = [0, 0, -1, 0, 0, 0, 0]
_SCALE = 1 << 192


def _fields(value, keys, code):
    require(type(value) is dict and value.keys() == set(keys), code)


def _pin(value):
    require(type(value) is str and _PIN.fullmatch(value) is not None, "ANTECEDENT_PIN")
    return value


def _name(value):
    require(type(value) is str and _NAME.fullmatch(value) is not None, "ANTECEDENT_NAME")
    return value


def _clock(value):
    require(type(value) is int and 0 <= value < 2**63, "ANTECEDENT_CLOCK")
    return value


def _band(value):
    require(type(value) is list and len(value) == 2, "ANTECEDENT_BAND")
    lo, hi = map(read, value)
    require(0 <= lo <= hi, "ANTECEDENT_BAND")
    return lo, hi


def _roster(values, minimum, maximum, code):
    require(type(values) is list and minimum <= len(values) <= maximum, code)
    return values


def _selection(value, kinds):
    if value is not None:
        _fields(value, ("kind", "original"), "ANTECEDENT_SELECTION")
        require(value["kind"] in kinds, "ANTECEDENT_SELECTION_KIND")
        _pin(value["original"])
    return value


def _request(request):
    _fields(request, ("format", "scope", "model", "mode", "start_utc_s", "issue_utc_s", "cutoff_utc_s",
                      "states", "channels", "initial", "slabs", "tolerance_si"), "ANTECEDENT_REQUEST")
    require(request["format"] == REQUEST and request["mode"] in ("ungauged", "assisted"), "ANTECEDENT_REQUEST")
    _pin(request["scope"])
    _pin(request["model"])
    start, issue, cutoff = (_clock(request[key]) for key in ("start_utc_s", "issue_utc_s", "cutoff_utc_s"))
    require(start <= cutoff <= issue and start < issue and read(request["tolerance_si"]) > 0, "ANTECEDENT_CLOCK")
    states = {}
    dimension = None
    for state in _roster(request["states"], 1, 24, "ANTECEDENT_STATE_ROSTER"):
        _fields(state, ("id", "port", "support", "unit", "admissible_si"), "ANTECEDENT_STATE")
        name = _name(state["id"])
        port = _pin(state["port"])
        _pin(state["support"])
        unit = unit_type(state["unit"])
        require(name not in states and all(row["port"] != port for row in states.values())
                and (dimension is None or unit == dimension), "ANTECEDENT_STATE_ROSTER")
        dimension = unit
        lo, _ = _band(state["admissible_si"])
        require(lo == 0, "ANTECEDENT_STATE_DOMAIN", "This positive-inventory route needs a zero lower admissibility face")
        states[name] = state
    channels = {}
    for item in _roster(request["channels"], 0, 24, "ANTECEDENT_CHANNELS"):
        _fields(item, ("id", "kind", "support"), "ANTECEDENT_CHANNEL")
        name = _name(item["id"])
        require(name not in channels and item["kind"] in ("forcing", "upstream", "boundary_input"), "ANTECEDENT_CHANNEL")
        channels[name] = {"id": name, "kind": item["kind"], "support": _pin(item["support"])}
    _selection(request["initial"], ("initial_snapshot",))
    cursor = start
    for slab in _roster(request["slabs"], 1, 256, "ANTECEDENT_SLAB_ROSTER"):
        _fields(slab, ("support_utc_s", "operator", "inputs", "restart"), "ANTECEDENT_SLAB")
        left, right = map(_clock, _roster(slab["support_utc_s"], 2, 2, "ANTECEDENT_SLAB"))
        require(left == cursor < right <= issue, "ANTECEDENT_SLAB_PARTITION")
        cursor = right
        _selection(slab["operator"], ("positive_affine_operator",))
        _selection(slab["restart"], ("restart_snapshot",))
        require(type(slab["inputs"]) is dict and slab["inputs"].keys() == channels.keys(), "ANTECEDENT_INPUT_ROSTER")
        for selected in slab["inputs"].values():
            _selection(selected, ("issued_rate_band", "reviewed_gap_rate_band"))
    require(cursor == issue, "ANTECEDENT_SLAB_PARTITION")
    return states, channels, dimension


def _subject(request_pin, role, selection, support, channel=None):
    if selection is None:
        return None
    body = {"format": SUBJECT, "request": request_pin, "role": role, **selection, "support_utc_s": support}
    if channel is not None:
        body["channel"] = channel
    return {**body, "identity": digest(body)}


def _subjects(request, request_pin, channels):
    first = request["start_utc_s"]
    result = {"initial": _subject(request_pin, "opening", request["initial"], [first, first]), "slabs": []}
    for slab in request["slabs"]:
        span = slab["support_utc_s"]
        result["slabs"].append({"operator": _subject(request_pin, "operator", slab["operator"], span),
                                "restart": _subject(request_pin, "opening", slab["restart"], [span[0], span[0]]),
                                "inputs": {key: _subject(request_pin, "additive_input", slab["inputs"][key], span, channel)
                                           for key, channel in channels.items()}})
    return result


def subjects(request):
    """Return exact proof subjects without any original read or state propagation."""
    _, channels, _ = _request(request)
    return _subjects(request, digest(request), channels)


def _open(subject, proofs, reopen, *, cutoff, mode):
    if subject is None:
        return None, {"status": "OPEN_ORIGINAL_NOT_SELECTED"}
    identity = subject["identity"]
    pin = proofs.get(identity)
    receipt = None if pin is None or reopen is None else reopen(pin, subject)
    if receipt is None:
        return None, {"status": "OPEN_ORIGINAL_REPLAY", "subject": identity, "proof": pin}
    _fields(receipt, ("format", "subject", "proof", "original", "checker", "readiness_evidence",
                      "mode", "role", "usable_utc_s", "payload"), "ANTECEDENT_REPLAY")
    require(receipt["format"] == REPLAY and receipt["subject"] == identity and receipt["proof"] == pin
            and receipt["original"] == subject["original"]
            and type(receipt["payload"]) is dict, "ANTECEDENT_REPLAY_SUBJECT")
    _pin(receipt["checker"])
    for key in _roster(receipt["readiness_evidence"], 1, 32, "ANTECEDENT_READINESS_EVIDENCE"):
        _pin(key)
    lo, hi = map(_clock, _roster(receipt["usable_utc_s"], 2, 2, "ANTECEDENT_READINESS"))
    require(lo <= hi and receipt["mode"] in ("ungauged", "assisted"), "ANTECEDENT_READINESS")
    basis = {"subject": identity, "proof": pin, "original": receipt["original"], "checker": receipt["checker"],
             "readiness_evidence": receipt["readiness_evidence"], "usable_utc_s": [lo, hi], "kind": subject["kind"]}
    if hi > cutoff:
        return None, {**basis, "status": "OPEN_ORIGINAL_NOT_READY_AT_CUTOFF"}
    if receipt["role"] != "issue" or (mode == "ungauged" and receipt["mode"] != "ungauged"):
        return None, {**basis, "status": "OPEN_ORIGINAL_MODE_OR_ROLE"}
    return receipt["payload"], {**basis, "status": "REOPENED_FORECAST_TIME_ORIGINAL", "payload_sha256": digest(receipt["payload"])}


def _snapshot(payload, states, stamp):
    _fields(payload, ("time_utc_s", "basis", "bounds_si"), "ANTECEDENT_SNAPSHOT")
    require(payload["basis"] in ("observed_state", "regional_forecast", "model_forecast"),
            "ANTECEDENT_SNAPSHOT_BASIS")
    bounds = payload["bounds_si"]
    require(_clock(payload["time_utc_s"]) == stamp and type(bounds) is dict and bounds.keys() == states.keys(),
            "ANTECEDENT_SNAPSHOT")
    result = []
    for name, spec in states.items():
        if bounds[name] is None:
            result.append((None, None))
            continue
        lo, hi = _band(bounds[name])
        require(hi <= read(spec["admissible_si"][1]), "ANTECEDENT_SNAPSHOT_DOMAIN", name)
        result.append((lo, hi))
    return result


def _checked_snapshot(payload, evidence, states, stamp):
    if payload is None:
        return None
    try:
        bounds = _snapshot(payload, states, stamp)
        if payload["basis"] == "observed_state" and stamp > evidence["usable_utc_s"][0]:
            evidence.update(status="OPEN_ANTECEDENT_SNAPSHOT_CHRONOLOGY")
            return None
        evidence["basis"] = payload["basis"]
        return bounds
    except VerificationError as error:
        if error.code not in {"ANTECEDENT_SNAPSHOT_DOMAIN", "ANTECEDENT_BAND"}:
            raise
        evidence.update(status="OPEN_ANTECEDENT_SNAPSHOT_DOMAIN", diagnostic=error.code)
        return None


def _matrix(value, n):
    return [[read(entry) for entry in _roster(row, n, n, "ANTECEDENT_OPERATOR_MATRIX")]
            for row in _roster(value, n, n, "ANTECEDENT_OPERATOR_MATRIX")]


def _operator(payload, n):
    _fields(payload, ("unit_per_s", "temporal_scope", "lower", "upper"), "ANTECEDENT_OPERATOR")
    require(list(unit_type(payload["unit_per_s"])) == _INVERSE_TIME
            and payload["temporal_scope"] == "whole_slab_entrywise", "ANTECEDENT_OPERATOR_UNIT")
    low, high = (_matrix(payload[key], n) for key in ("lower", "upper"))
    require(all(lo <= hi and (i == j or lo >= 0) for i, (lr, hr) in enumerate(zip(low, high, strict=True))
                for j, (lo, hi) in enumerate(zip(lr, hr, strict=True)))
            and all(sum(column, Q(0)) <= 0 for column in zip(*low, strict=True)), "ANTECEDENT_OPERATOR_DOMAIN")
    return low, high


def _input(payload, states, dimension):
    _fields(payload, ("rate_unit", "sampling", "bands_si"), "ANTECEDENT_ADDITIVE_INPUT")
    expected = tuple(x + y for x, y in zip(dimension, _INVERSE_TIME, strict=True))
    values = payload["bands_si"]
    require(unit_type(payload["rate_unit"]) == expected and payload["sampling"] == "pointwise_rate_enclosure"
            and type(values) is dict and values.keys() == states.keys(),
            "ANTECEDENT_ADDITIVE_INPUT")
    return [_band(values[name]) for name in states]


def _restart(previous, replacement):
    result = []
    for (lo, hi), (a, b) in zip(previous, replacement, strict=True):
        lows = [value for value in (lo, a) if value is not None]
        highs = [value for value in (hi, b) if value is not None]
        lower = max(lows, default=None)
        upper = min(highs, default=None)
        if lower is not None and upper is not None and lower > upper:
            return None
        result.append((lower, upper))
    return result


def _rounded(q, direction):
    return Q(direction * ((direction * q * _SCALE) // 1), _SCALE)


def _tube(matrix, box, upper_source, caps, dt):
    """An upper-face barrier or a positive derivative ceiling for each state."""
    rows = []
    for i, coefficients in enumerate(matrix):
        others = sum((q * caps[j] for j, q in enumerate(coefficients) if j != i), Q(0))
        outward = coefficients[i] * caps[i] + others + upper_source[i]
        growth = max(Q(0), coefficients[i]) * caps[i] + others + upper_source[i]
        ok = outward <= 0 or box[i][1] + dt * growth <= caps[i]
        rows.append({"upper_face_rate_si": wire(outward), "upper_rate_si": wire(growth), "covered": ok})
    return rows


def _lower_only(previous, generator, sources, dt, known_positive):
    bounds, positive = [], set()
    for i, ((lo, _), source) in enumerate(zip(previous, sources, strict=True)):
        # e < 3 yields a rational lower factor for finite nonnegative loss.
        loss = max(Q(0), -generator[i][i] * dt)
        attained = (Q(0) if lo is None else lo) + dt * source
        if attained > 0 or i in known_positive:
            positive.add(i)
        exponent = ceil(loss)
        bound = _rounded(attained / 3**exponent, 1) if exponent <= 2048 else Q(0)
        bounds.append((bound if lo is not None or source > 0 else None, None))
    return bounds, positive


def _values(states, box):
    return {name: [None if v is None else wire(v) for v in band] for name, band in zip(states, box, strict=True)}


def advance(request, *, proofs=None, reopen=None, budget=None):
    """Reconstruct an issue-time state from authenticated antecedent pieces."""
    states, channels, dimension = _request(request)
    request_pin = digest(request)
    expected = _subjects(request, request_pin, channels)
    selected = [expected["initial"], *(item for slab in expected["slabs"]
                for item in (slab["operator"], slab["restart"], *slab["inputs"].values()))]
    pins = {item["identity"] for item in selected if item is not None}
    proofs = {} if proofs is None else proofs
    require(type(proofs) is dict and proofs.keys() <= pins, "ANTECEDENT_PROOF_ROSTER")
    for pin in proofs.values():
        _pin(pin)
    budget = Budget() if budget is None else budget
    cutoff, mode = request["cutoff_utc_s"], request["mode"]
    hold = {"proofs": proofs, "reopen": reopen, "cutoff": cutoff, "mode": mode}
    empty = [(None, None)] * len(states)
    caps = [read(state["admissible_si"][1]) for state in states.values()]
    opening, origin = _open(expected["initial"], **hold)
    stock = _checked_snapshot(opening, origin, states, request["start_utc_s"]) or empty
    positive = {i for i, (lo, _) in enumerate(stock) if lo is not None and lo > 0}
    stages, resets, missing = [], [], []
    for slab, selection in zip(request["slabs"], expected["slabs"], strict=True):
        left, right = slab["support_utc_s"]
        step = {"support_utc_s": [left, right]}
        blocked_restart = False
        if selection["restart"] is not None:
            payload, restart = _open(selection["restart"], **hold)
            restart["preceding_comparison_si"] = _values(states, stock)
            complete_before = all(lo is not None and hi is not None for lo, hi in stock)
            replacement = _checked_snapshot(payload, restart, states, left)
            if replacement is None:
                stock, positive = empty, set()
                blocked_restart = True
            else:
                stock = _restart(stock, replacement) if complete_before else replacement
                restart["policy"] = ("INTERSECT_SAME_STATE_ENCLOSURES" if complete_before
                                     else "REPLACE_OPEN_HISTORY_WITH_ADMITTED_RESTART")
                if stock is None:
                    stock, positive = empty, set()
                    blocked_restart = True
                    restart["status"] = "OPEN_DISJOINT_RESTART_ENCLOSURES"
                else:
                    positive = {i for i, (lo, _) in enumerate(stock) if lo is not None and lo > 0}
                    resets.append(left)
            step["restart"] = restart
        step["opening_si"] = _values(states, stock)
        operator, regulated = _open(selection["operator"], **hold)
        if operator is not None:
            try:
                operator = _operator(operator, len(states))
            except VerificationError as error:
                if error.code != "ANTECEDENT_OPERATOR_DOMAIN":
                    raise
                operator = None
                regulated.update(status="OPEN_ANTECEDENT_OPERATOR_DOMAIN", diagnostic=error.code)
        step["operator"] = regulated
        source_lower, source_upper = [Q(0)] * len(states), [Q(0)] * len(states)
        step["inputs"], input_open, invalid_input = {}, [], False
        for key, subject in selection["inputs"].items():
            payload, observed = _open(subject, **hold)
            step["inputs"][key] = observed
            if payload is None:
                input_open.append(key)
                continue
            try:
                bands = _input(payload, states, dimension)
            except VerificationError as error:
                if error.code != "ANTECEDENT_BAND":
                    raise
                invalid_input = True
                observed.update(status="OPEN_ANTECEDENT_INPUT_DOMAIN", diagnostic=error.code)
                continue
            for i, (lo, hi) in enumerate(bands):
                source_lower[i] += lo
                source_upper[i] += hi
        dt = Q(right - left)
        if blocked_restart:
            step["status"] = "OPEN_ANTECEDENT_RESTART"
        elif operator is None:
            stock, positive = empty, set()
            step["status"] = "OPEN_ANTECEDENT_OPERATOR"
        elif invalid_input:
            stock, positive = empty, set()
            step["status"] = "OPEN_ANTECEDENT_INPUT_DOMAIN"
        elif not any(lo is not None for lo, _ in stock):
            step["status"] = "OPEN_ANTECEDENT_INITIAL_STATE"
        else:
            low, high = operator
            if input_open or any(hi is None for _, hi in stock):
                stock, positive = _lower_only(stock, low, source_lower, dt, positive)
                step["status"] = "CONDITIONAL_ANTECEDENT_LOWER_ONLY"
                step["full_path_admissibility"] = "OPEN"
            else:
                barrier = _tube(high, stock, source_upper, caps, dt)
                step["domain_check"] = barrier
                if not all(row["covered"] for row in barrier):
                    stock, positive = empty, set()
                    step["status"] = "OPEN_ANTECEDENT_INTERIOR_DOMAIN"
                else:
                    try:
                        enclosed = positive_affine_box(low, high, source_lower, source_upper, stock, dt,
                                                       tolerance=read(request["tolerance_si"]), budget=budget)
                        lower, positive = _lower_only(stock, low, source_lower, dt, positive)
                        stock = [(max(_rounded(a, 1), lower[i][0]), min(_rounded(b, -1), caps[i]))
                                 for i, (a, b) in enumerate(enclosed.bands)]
                        require(all(0 <= a <= b for a, b in stock), "ANTECEDENT_COMPARISON_DOMAIN")
                        step["status"] = "CONDITIONAL_ANTECEDENT_INTERVAL"
                        step["numerical_bound"] = {
                            "lower_series_terms": enclosed.lower_reference.terms,
                            "upper_series_terms": enclosed.scaled_upper_reference.terms,
                            "lower_tail_upper_si": wire(_rounded(enclosed.lower_reference.l1_tail_upper, -1)),
                            "upper_tail_before_growth_si": wire(_rounded(enclosed.scaled_upper_reference.l1_tail_upper, -1)),
                            "upper_growth_factor_upper": wire(_rounded(enclosed.upper_growth_factor, -1)),
                            "outward_projection_quantum_si": wire(Q(1, _SCALE)),
                        }
                    except VerificationError as error:
                        if error.code not in RESOURCE_CODES | {
                            "AFFINE_INPUT_BITS", "AFFINE_BOX_GROWTH_SUBDIVISION_REQUIRED", "AFFINE_SEGMENT_SUBDIVISION_REQUIRED",
                            "AFFINE_TAIL_NOT_ENCLOSED", "DECAY_SCOPE",
                        }:
                            raise
                        stock, positive = _lower_only(stock, low, source_lower, dt, positive)
                        step.update(status="CONDITIONAL_ANTECEDENT_LOWER_ONLY", diagnostic=error.code)
        if step["status"] == "CONDITIONAL_ANTECEDENT_LOWER_ONLY":
            step["lower_comparison_premises"] = [
                "positive_operator_on_actual_admissible_trajectory",
                "unresolved_additive_inputs_are_nonnegative",
                "no_unreviewed_operation_or_boundary_loss",
            ]
        step["closing_si"] = _values(states, stock)
        step["positive_comparison_states"] = [name for i, name in enumerate(states) if i in positive]
        if step["status"] != "CONDITIONAL_ANTECEDENT_INTERVAL":
            missing.append([left, right])
        stages.append({**step, "identity": digest(step)})
    full = stages[-1]["status"] == "CONDITIONAL_ANTECEDENT_INTERVAL"
    body = {"format": RESULT, "request": request_pin, "model": request["model"], "scope": request["scope"],
            "issue_utc_s": request["issue_utc_s"], "cutoff_utc_s": cutoff, "mode": mode, "opening_source": origin,
            "slabs": stages, "open_history_supports": missing, "restarts_utc_s": resets,
            "status": "CONDITIONAL_DATED_OPENING_INTERVAL" if full else "OPEN_DATED_OPENING_INTERVAL",
            "opening_state_si": _values(states, stock) if full else None,
            "conditional_comparison_si": _values(states, stock),
            "full_antecedent_history_covered": not missing and not resets,
            "physical_qualification_established": False, "forecast_issued": False}
    return {**body, "identity": digest(body)}
