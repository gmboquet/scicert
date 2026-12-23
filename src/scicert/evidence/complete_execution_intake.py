"""Prepare original coverage and observed executions for the GeoLean intake."""

from collections.abc import Mapping

from ..core.budget import Budget
from ..core.codec import canonical, decode, raw_digest
from ..core.errors import require
from ..core.measures import measure_type
from ..numerics.rational import format_q, rational
from .geolean_handoff_common import fields, original_reader, verify_source_index


RISK_REQUEST = "geolean-complete-execution-risk-request/1"
RISK_REPORT = "geolean-complete-execution-risk/1"
OBSERVED_REQUEST = "geolean-complete-execution-observed-request/1"
OBSERVED_REPORT = "geolean-complete-execution-observed/1"
RESULT = "scicert-complete-execution-preparation/1"
INTAKE = "GEOLEAN-IN-W44-A02"
RISK_THEOREM = "GeoLean.Statistics.CompleteExecutionSource.OriginalRiskCertificate.conditional_coverage"
OBSERVED_THEOREM = "GeoLean.Statistics.CompleteExecutionSource.OriginalObservedCertificate.original_documents"
SCOPE_ROLES = ("parameter_space", "law_family", "target", "procedure", "execution_envelope")
RUN_ROLES = ("parameter", "input", "attempt")


def _q(value, budget):
    bits = min(256, budget.limits.input_integer_bits)
    return budget.fraction(rational(value, bits))


def _materials(documents, originals, budget):
    require(all(type(raw) is bytes for raw in documents), "COMPLETE_EXECUTION_BYTES")
    require(sum(map(len, documents)) <= budget.limits.bytes, "BYTE_LIMIT")
    require(isinstance(originals, Mapping), "COMPLETE_EXECUTION_ORIGINALS")
    pins = [raw_digest(raw) for raw in documents]
    return pins, original_reader(originals.__getitem__, frozenset(pins), prefix="COMPLETE_EXECUTION")


def _risk_request(raw, budget):
    request = fields(decode(raw, budget.limits), ("format", "declaration"), "COMPLETE_EXECUTION_RISK_REQUEST")
    require(request["format"] == RISK_REQUEST, "COMPLETE_EXECUTION_RISK_REQUEST")
    return request["declaration"]


def _declaration(value, read, budget):
    selected = fields(value, ("originals", "output_type", "sampling_risk", "execution_risk"), "COMPLETE_EXECUTION_SCOPE")
    original = fields(selected["originals"], SCOPE_ROLES, "COMPLETE_EXECUTION_SCOPE")
    for role in SCOPE_ROLES:
        verify_source_index(original[role], read, budget, prefix="COMPLETE_EXECUTION")
    measure_type(selected["output_type"])
    sampling = _q(selected["sampling_risk"], budget)
    execution = _q(selected["execution_risk"], budget)
    total = budget.fraction(sampling + execution)
    require(sampling >= 0 and execution >= 0 and total <= 1, "COMPLETE_EXECUTION_RISK_BUDGET")
    return total


def prepare_original_execution_risk(request_raw, report_raw, *, adopted_request_sha256, originals, budget=None):
    """Bind the all-admissible-executions failure bound to the selected law and declaration."""
    budget = budget or Budget()
    limits = budget.limits
    (request_pin, report_pin), read = _materials((request_raw, report_raw), originals, budget)
    require(request_pin == adopted_request_sha256, "COMPLETE_EXECUTION_SELECTION")
    declaration = _risk_request(request_raw, budget)
    report = fields(decode(report_raw, limits), ("format", "declaration", "failure_upper"),
                    "COMPLETE_EXECUTION_RISK_REPORT")
    require(report["format"] == RISK_REPORT, "COMPLETE_EXECUTION_RISK_REPORT")
    require(canonical(report["declaration"], limits) == canonical(declaration, limits), "COMPLETE_EXECUTION_SCOPE")
    upper = _declaration(declaration, read, budget)
    require(_q(report["failure_upper"], budget) == upper, "COMPLETE_EXECUTION_FAILURE_BOUND")
    return {
        "format": RESULT, "status": "OPEN", "profile": "all-admissible-executions",
        "request_sha256": request_pin, "report_sha256": report_pin, "declaration": declaration,
        "failure_upper": format_q(upper), "formal_intake": INTAKE, "required_theorem": RISK_THEOREM,
        "kernel_checked": False, "actual_sampling_established": False, "uniform_execution_bound_established": False,
    }


def _observed_outcome(value, budget):
    code = "COMPLETE_EXECUTION_OUTCOME"
    require(type(value) is dict, code)
    kind = value.get("kind")
    if kind == "failed":
        fields(value, ("kind", "reason"), code)
        require(value["reason"] in ("numerical", "interrupted", "exhausted"), code)
    else:
        fields(value, ("kind", "interval"), code)
        require(kind in ("reported", "conservative_fallback"), code)
        interval = fields(value["interval"], ("lower", "upper"), code)
        require(_q(interval["lower"], budget) <= _q(interval["upper"], budget), "COMPLETE_EXECUTION_REVERSED_INTERVAL")
    return value


def prepare_original_observed_execution(request_raw, report_raw, risk_request_raw, *,
                                         adopted_request_sha256, adopted_risk_sha256, originals, budget=None):
    """Preserve the selected observed attempt and its authority under the original study declaration."""
    budget = budget or Budget()
    limits = budget.limits
    (request_pin, report_pin, risk_pin), read = _materials((request_raw, report_raw, risk_request_raw), originals, budget)
    require((request_pin, risk_pin) == (adopted_request_sha256, adopted_risk_sha256), "COMPLETE_EXECUTION_SELECTION")
    request = fields(decode(request_raw, limits), ("format", "selection"), "COMPLETE_EXECUTION_OBSERVED_REQUEST")
    report = fields(decode(report_raw, limits), ("format", "selection", "outcome"), "COMPLETE_EXECUTION_OBSERVED_REPORT")
    require(request["format"] == OBSERVED_REQUEST and report["format"] == OBSERVED_REPORT, "COMPLETE_EXECUTION_FORMAT")
    selection = fields(request["selection"], ("declaration", "run"), "COMPLETE_EXECUTION_OBSERVED_SCOPE")
    risk_declaration = _risk_request(risk_request_raw, budget)
    require(canonical(selection["declaration"], limits) == canonical(risk_declaration, limits),
            "COMPLETE_EXECUTION_STUDY_SCOPE")
    require(canonical(report["selection"], limits) == canonical(selection, limits), "COMPLETE_EXECUTION_OBSERVED_SCOPE")
    _declaration(risk_declaration, read, budget)
    run = fields(selection["run"], RUN_ROLES, "COMPLETE_EXECUTION_RUN")
    for role in RUN_ROLES:
        verify_source_index(run[role], read, budget, prefix="COMPLETE_EXECUTION")
    outcome = _observed_outcome(report["outcome"], budget)
    return {
        "format": RESULT, "status": "OPEN", "profile": "observed-execution",
        "request_sha256": request_pin, "report_sha256": report_pin, "risk_request_sha256": risk_pin,
        "selection": selection, "outcome": outcome, "formal_intake": INTAKE, "required_theorem": OBSERVED_THEOREM,
        "kernel_checked": False, "realized_target_membership_established": False,
        "actual_sampling_established": False, "uniform_execution_bound_established": False,
    }
