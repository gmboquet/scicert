"""Prepare source-bound conditional inference and descriptive diagnostics."""

from ..core.budget import Budget
from ..core.codec import canonical, decode, raw_digest
from ..core.errors import require
from ..core.measures import measure_type
from ..numerics.rational import rational
from .geolean_handoff_common import LIMITS, fields, original_reader, verify_source_index

_PREFIX = "INFERENCE_TARGET"
_REQUEST_ROLES = ("original", "candidate", "estimand", "method")
_TARGET_ROLES = {
    "posterior": ("law", "simulator", "prior"),
    "deterministic_inverse": ("forward", "compatible_class", "measurements"),
    "causal": ("compatible_class", "observed_law", "intervention"),
}
_EVIDENCE_TARGET_ROLES = {
    "observational": ("law", "population", "measurement_support"),
    "learned": ("evaluation_law", "predictor", "evaluation_population", "loss"),
}
_PARTITIONS = ("fitting", "calibration", "held_out")
_CONDITION_ROLES = {
    "full": ("observation",),
    "summary": ("summary_map", "observed_summary"),
    "approximate": ("summary_map", "observed_summary", "discrepancy"),
}
_BOUND_KINDS = ("outer", "sharp", "attained")
_PROPOSAL_ROLES = ("proposal", "run", "finite_error", "numerical_error")
_DIAGNOSTIC_PURPOSES = ("simulation_rank", "convergence", "numerical_residual", "predictive_check")


def _q(value, budget):
    return budget.fraction(rational(value, min(256, budget.limits.input_integer_bits)))


def _kind(value, allowed, code):
    require(type(value) is dict and type(value.get("kind")) is str and value["kind"] in allowed, code)
    return value["kind"]


def _request(raw, material, budget, *, target_roles=_TARGET_ROLES):
    code = _PREFIX + "_REQUEST"
    request = fields(decode(raw, budget.limits),
                     ("format", *_REQUEST_ROLES, "output_type", "target"), code)
    require(request["format"] == "geolean-inference-target-request/1", code)
    measure_type(request["output_type"])
    for role in _REQUEST_ROLES:
        material(request[role])

    target = request["target"]
    code = _PREFIX + "_TARGET"
    kind = _kind(target, target_roles, code)
    roles = target_roles[kind]
    extra = {
        "posterior": ("conditioning",),
        "causal": ("lower_claim", "upper_claim"),
        "optimization": ("direction", "requested_gap"),
    }
    fields(target, ("kind", *roles, *extra.get(kind, ())), code)
    for role in roles:
        material(target[role])
    if kind == "posterior":
        condition = target["conditioning"]
        code = _PREFIX + "_CONDITIONING"
        rule = _kind(condition, _CONDITION_ROLES, code)
        roles = _CONDITION_ROLES[rule]
        if rule == "approximate":
            fields(condition, ("kind", *roles, "tolerance"), code)
            require(_q(condition["tolerance"], budget) >= 0, code)
        else:
            fields(condition, ("kind", *roles), code)
        for role in roles:
            material(condition[role])
    elif kind == "causal":
        require(target["lower_claim"] in _BOUND_KINDS and target["upper_claim"] in _BOUND_KINDS, code)
    elif kind == "optimization":
        require(target["direction"] in ("minimize", "maximize") and _q(target["requested_gap"], budget) >= 0, code)
    return request


def _packet(raw, request, wire_format, keys, limits, code):
    packet = fields(decode(raw, limits), ("format", "selected", *keys), code)
    require(packet["format"] == wire_format, code)
    require(canonical(packet["selected"], limits) == canonical(request, limits),
            _PREFIX + "_REQUEST_MISMATCH")
    return packet


def _result_profile(profile, request, material, budget):
    code = _PREFIX + "_PROFILE"
    target = request["target"]
    kind = target["kind"]
    if kind == "posterior":
        fields(profile, ("kind", "query", "estimate", "numeric_radius", "computation"), code)
        require(profile["kind"] == "bayesian" and profile["query"] == request["estimand"], code)
        material(profile["query"])
        estimate = _q(profile["estimate"], budget)
        radius = _q(profile["numeric_radius"], budget)
        require(radius >= 0, code)
        computation = profile["computation"]
        mode = _kind(computation, ("exact", "proposal"), code)
        if mode == "exact":
            fields(computation, ("kind",), code)
            require(0 <= estimate <= 1 and radius == 0, code)
        else:
            fields(computation, ("kind", *_PROPOSAL_ROLES), code)
            for role in _PROPOSAL_ROLES:
                material(computation[role])
    elif kind == "deterministic_inverse":
        fields(profile, ("kind", "solutions", "status"), code)
        require(profile["kind"] == "inverse" and profile["status"] in ("feasible", "infeasible"), code)
        material(profile["solutions"])
    else:
        fields(profile, ("kind", "lower", "upper", "lower_kind", "upper_kind"), code)
        require(profile["kind"] == "identified"
                and profile["lower_kind"] == target["lower_claim"]
                and profile["upper_kind"] == target["upper_claim"]
                and _q(profile["lower"], budget) <= _q(profile["upper"], budget), code)


def prepare_original_inference(request_raw, result_raw, *, adopted_request_sha256, originals,
                               diagnostic_raw=None, restricted=(), budget=None):
    """Bind raw sources and candidate claims to an independently selected request."""
    budget = budget or Budget(LIMITS)
    require(type(request_raw) is bytes and len(request_raw) <= budget.limits.bytes, _PREFIX + "_REQUEST")
    request_pin = raw_digest(request_raw)
    require(request_pin == adopted_request_sha256, _PREFIX + "_REQUEST_IDENTITY")
    blocked = frozenset(restricted)
    read = original_reader(originals, blocked, prefix=_PREFIX)

    def material(reference):
        return verify_source_index(reference, read, budget, prefix=_PREFIX)

    request = _request(request_raw, material, budget)
    result = _packet(result_raw, request, "geolean-inference-conditioned-result/1",
                     ("profile",), budget.limits, _PREFIX + "_RESULT")
    _result_profile(result["profile"], request, material, budget)
    result_pin = raw_digest(result_raw)
    require(not blocked.intersection((request_pin, result_pin)), _PREFIX + "_RESTRICTED")

    diagnostic = None
    if diagnostic_raw is not None:
        code = _PREFIX + "_DIAGNOSTIC"
        packet = _packet(diagnostic_raw, request, "geolean-inference-diagnostic/1",
                         ("purpose", "evaluation_scope", "outcome"), budget.limits, code)
        require(packet["purpose"] in _DIAGNOSTIC_PURPOSES, code)
        pin = raw_digest(diagnostic_raw)
        require(pin not in blocked, _PREFIX + "_RESTRICTED")
        diagnostic = {
            "sha256": pin,
            "purpose": packet["purpose"],
            "authority": "descriptive",
            "evaluation_scope": material(packet["evaluation_scope"]),
            "outcome": material(packet["outcome"]),
        }

    return {
        "format": "scicert-inference-source-preparation/1",
        "status": "PENDING_NATIVE_MEANING",
        "request_sha256": request_pin,
        "result_sha256": result_pin,
        "request": request,
        "candidate_profile": result["profile"],
        "diagnostic": diagnostic,
    }


def _row_references(values, material, budget, code):
    require(type(values) is list and len(values) <= budget.limits.objects, code)
    pins = [material(reference) for reference in values]
    require(len(set(pins)) == len(pins), code)
    return pins


def _protected_rows(method, profile, material, budget):
    code = "INFERENCE_TARGET_PROTECTED_ROWS"
    fields(method, ("original_role", "route", "protected"), code)
    require(method["original_role"] == "evaluation-method"
            and method["route"] == "population support predictive risk", code)
    partitions = fields(method["protected"], _PARTITIONS, code)
    roles = {stage: _row_references(partitions[stage], material, budget, code) for stage in _PARTITIONS}
    fit, calibration, held_out = (set(roles[stage]) for stage in _PARTITIONS)
    require(held_out and fit.isdisjoint(calibration | held_out) and calibration.isdisjoint(held_out), code)
    observed = _row_references(profile["observed_rows"], material, budget, code)
    observed_set = set(observed)
    require(observed_set <= held_out, code)
    return {
        "registered": roles,
        "observed": observed,
        "unevaluated_held_out": [pin for pin in roles["held_out"] if pin not in observed_set],
    }


def prepare_original_inference_evidence(request_raw, result_raw, *, adopted_request_sha256, originals,
                                        restricted=(), budget=None):
    """Bind observed or predictive evidence to its adopted estimand and original evaluation roles."""
    budget = budget or Budget(LIMITS)
    limits = budget.limits
    code = "INFERENCE_TARGET_EVIDENCE"
    require(type(request_raw) is bytes and type(result_raw) is bytes, code)
    require(len(request_raw) + len(result_raw) <= limits.bytes, "BYTE_LIMIT")
    request_pin, result_pin = raw_digest(request_raw), raw_digest(result_raw)
    require(request_pin == adopted_request_sha256, _PREFIX + "_REQUEST_IDENTITY")
    blocked = frozenset(restricted)
    require(not blocked.intersection((request_pin, result_pin)), _PREFIX + "_RESTRICTED")
    read = original_reader(originals, blocked | {result_pin}, prefix=_PREFIX)

    def material(reference):
        return verify_source_index(reference, read, budget, prefix=_PREFIX)

    request = _request(request_raw, material, budget, target_roles=_EVIDENCE_TARGET_ROLES)
    result = _packet(result_raw, request, "geolean-inference-evidence-result/1", ("profile",), limits, code)
    target = request["target"]
    profile = result["profile"]
    protected_rows = None
    if target["kind"] == "observational":
        fields(profile, ("kind", "population", "support", "band"), code)
        require(profile["kind"] == "observed", code)
        role_bindings = {"population": "population", "support": "measurement_support"}
    else:
        fields(profile, ("kind", "population", "predictor", "loss", "observed_rows", "band"), code)
        require(profile["kind"] == "predicted", code)
        role_bindings = {"population": "evaluation_population", "predictor": "predictor", "loss": "loss"}
        method = decode(read(request["method"]["sha256"], limits.bytes), limits)
        protected_rows = _protected_rows(method, profile, material, budget)
    for result_role, target_role in role_bindings.items():
        require(material(profile[result_role]) == target[target_role]["sha256"], code)
    band = fields(profile["band"], ("lower", "upper"), code)
    require(_q(band["lower"], budget) <= _q(band["upper"], budget), code)
    return {
        "format": "scicert-inference-evidence-preparation/1",
        "status": "PENDING_NATIVE_MEANING",
        "request_sha256": request_pin,
        "result_sha256": result_pin,
        "request": request,
        "profile": profile,
        "protected_rows": protected_rows,
        "causal_effect_established": False,
        "mechanism_identified": False,
        "independent_confirmation_established": False,
    }
