"""Host correspondence for the exact normalized doubling-map model.

The context inventory comes from the GeoLean long-horizon originals. The
checked report concerns one selected target. Native proof and physical scope
require their own evidence.
"""
from collections.abc import Mapping

from ..core.budget import Budget, Limits
from ..core.codec import canonical, decode, raw_digest
from ..core.errors import require
from .dynamics_certificates import _fields
from .rational import format_q, rational


DOUBLING_REQUEST = "geolean-long-horizon-request/1"
DOUBLING_REPORT = "geolean-long-horizon-report/1"
DOUBLING_RESULT = "scicert-doubling-horizon-result/1"
_WIRE_MAX_STEP = 65535
_WIRE_RATIONAL_BITS = 256
_CONTEXTS = {
    "model": b"Double the angle modulo a unit turn at each discrete step.\n",
    "observable": b"Read the unique scalar representative in the half-open interval [0,1).\n",
    "orbit": b"Use exact discrete iterations of the selected initial angle with no stationarity assumption.\n",
    "zero": b"The exact original normalized initial angle is 0.\n",
    "quarter": b"The exact original normalized initial angle is 1/4.\n",
    "uniform": b"The initial angle has the uniform distribution on one full turn.\n",
    "invariance": b"The selected initial law is normalized Haar measure on the real unit additive circle.\n",
}
_CONTEXT_ROLES = frozenset({"model", "observable", "initial_or_law", "assumptions"})
_TARGET_FIELDS = {
    "same_initial": {"kind", "initial"},
    "uniform_mean": {"kind"},
    "finite_history": {"kind", "initial", "window"},
    "first_crossing": {"kind", "initial", "threshold", "window"},
}


def _context_names(kind, initial_text):
    if kind == "uniform_mean":
        return "uniform", "invariance"
    require(initial_text in ("0/1", "1/4"), "DOUBLING_INITIAL_CONTEXT")
    return ("zero" if initial_text == "0/1" else "quarter"), "orbit"


def _check_context(declaration, contexts, initial_name, assumption_name):
    roles = {"model": "model", "observable": "observable",
             "initial_or_law": initial_name, "assumptions": assumption_name}
    for role, name in roles.items():
        raw = contexts[role]
        require(raw == _CONTEXTS[name], "DOUBLING_CONTEXT_SEMANTICS", role)
        record = _fields(declaration[role], {"bytes", "sha256"}, "DOUBLING_CONTEXT_FIELDS")
        require(type(record["bytes"]) is int and record["bytes"] == len(raw)
                and record["sha256"] == raw_digest(raw), "DOUBLING_CONTEXT_IDENTITY", role)


def _angle(value, budget):
    return rational(value, min(_WIRE_RATIONAL_BITS, budget.limits.input_integer_bits))


def _trajectory_values(initial, first, count, budget):
    angle = initial
    for _ in range(first):
        angle = budget.fraction((2 * angle) % 1)
    for offset in range(count):
        budget.tick()
        yield angle
        if offset + 1 < count:
            angle = budget.fraction((2 * angle) % 1)


def _finite_report(target, declaration, maximum_steps, budget):
    window = _fields(target["window"], {"first", "count"}, "DOUBLING_WINDOW_FIELDS")
    first, count = window["first"], window["count"]
    require(type(first) is int and type(count) is int and 0 <= first <= _WIRE_MAX_STEP
            and 0 < count <= _WIRE_MAX_STEP, "DOUBLING_WINDOW")
    require(first + count <= maximum_steps, "DOUBLING_STEP_LIMIT")
    transient = "retain_from_initial" if first == 0 else {"drop_before": first}
    require(canonical(declaration["transient"]) == canonical(transient),
            "DOUBLING_TRANSIENT")
    initial = _angle(target["initial"], budget)
    values = _trajectory_values(initial, first, count, budget)
    if target["kind"] == "finite_history":
        require(declaration["authority"] == "exact_history", "DOUBLING_AUTHORITY")
        return {"kind": "history", "values": [format_q(value) for value in values]}
    require(declaration["authority"] == "exact_crossing", "DOUBLING_AUTHORITY")
    threshold = _angle(target["threshold"], budget)
    require(0 <= threshold <= 1, "DOUBLING_THRESHOLD")
    hit = next((offset for offset, value in enumerate(values) if value >= threshold), None)
    return {"kind": "first_hit", "offset": hit}


def _expected_report(target, declaration, maximum_steps, budget):
    kind = target["kind"]
    if kind == "uniform_mean":
        require(declaration["law_status"] == "uniform_invariant", "DOUBLING_LAW")
        require(declaration["transient"] == "not_applicable", "DOUBLING_TRANSIENT")
        require(declaration["authority"] == "invariant_probability", "DOUBLING_AUTHORITY")
        return {"kind": "angular_mean", "value": "1/2"}

    require(declaration["law_status"] == "no_stationarity_assumed", "DOUBLING_LAW")
    if kind == "same_initial":
        require(_angle(target["initial"], budget) == 0, "DOUBLING_INITIAL")
        require(declaration["transient"] == "retain_from_initial", "DOUBLING_TRANSIENT")
        require(declaration["authority"] == "exact_orbit", "DOUBLING_AUTHORITY")
        return {"kind": "constant_orbit", "value": "0/1"}
    return _finite_report(target, declaration, maximum_steps, budget)


def verify_doubling_horizon(request_raw: bytes, packet_raw: bytes, *,
                            adopted_digest: str, contexts: Mapping[str, bytes],
                            maximum_steps: int, limits: Limits | None = None) -> dict:
    """Check the selected original request and exact target report against the fixed model."""
    budget = Budget(limits)
    limits = budget.limits
    require(type(request_raw) is bytes and type(packet_raw) is bytes, "BYTE_INPUT_REQUIRED")
    require(isinstance(contexts, Mapping) and contexts.keys() == _CONTEXT_ROLES
            and all(type(raw) is bytes for raw in contexts.values()), "DOUBLING_CONTEXTS")
    require(len(request_raw) + len(packet_raw) + sum(map(len, contexts.values())) <= limits.bytes,
            "BYTE_LIMIT")
    require(type(maximum_steps) is int and maximum_steps >= 0, "DOUBLING_STEP_LIMIT")
    require(raw_digest(request_raw) == adopted_digest, "DOUBLING_REQUEST_PIN")
    request = _fields(decode(request_raw, limits), {"format", "declaration"}, "DOUBLING_REQUEST")
    packet = _fields(decode(packet_raw, limits), {"format", "declaration", "report"}, "DOUBLING_PACKET")
    require(request["format"] == DOUBLING_REQUEST and packet["format"] == DOUBLING_REPORT,
            "DOUBLING_FORMAT")
    declaration = _fields(request["declaration"], _CONTEXT_ROLES | {
        "target", "metric", "transient", "law_status", "authority",
    }, "DOUBLING_DECLARATION")
    require(canonical(packet["declaration"], limits) == canonical(declaration, limits),
            "DOUBLING_TARGET_BINDING")
    require(declaration["metric"] == "exact_angle", "DOUBLING_METRIC")
    target = declaration["target"]
    require(type(target) is dict and type(target.get("kind")) is str, "DOUBLING_TARGET")
    kind = target["kind"]
    require(kind in _TARGET_FIELDS, "DOUBLING_TARGET")
    _fields(target, _TARGET_FIELDS[kind], "DOUBLING_TARGET")
    _check_context(declaration, contexts, *_context_names(kind, target.get("initial")))

    expected = _expected_report(target, declaration, maximum_steps, budget)
    require(canonical(packet["report"], limits) == canonical(expected, limits),
            "DOUBLING_REPORT_MISMATCH")
    return {
        "format": DOUBLING_RESULT,
        "status": "HOST_RESULT_VERIFIED",
        "request_digest": adopted_digest,
        "packet_digest": raw_digest(packet_raw),
        "declaration": declaration,
        "report": expected,
        "maximum_steps": maximum_steps,
        "native_kernel_checked": False,
        "empirical_qualification_established": False,
    }
