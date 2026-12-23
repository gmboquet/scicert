"""Prepare original requests and conditional method reports for GeoLean intake."""

from collections.abc import Mapping
from fractions import Fraction

from ..core.budget import Budget
from ..core.codec import canonical, decode, raw_digest
from ..core.errors import require
from ..core.measures import measure_type
from ..numerics.rational import format_q, rational
from . import bounded_iid, conformal, sequential
from .geolean_handoff_common import fields, original_reader, verify_source_index
from .importance_moment_intake import REQUEST as IMPORTANCE_REQUEST, prepare_original_importance_moment
from .statistical_study import prepare_original_statistical_study

RESULT = "scicert-statistical-family-preparation/1"
PREFIX = "STATISTICAL_FAMILY"


def _q(value, budget):
    return budget.fraction(rational(value, min(256, budget.limits.input_integer_bits)))


def _sequential(declaration, report, material, budget):
    fields(declaration, ("originals", "claim", "goal"), "FAMILY_SEQUENTIAL_SCOPE")
    originals = fields(declaration["originals"], ("law", "filtration", "ideal_process", "numerical_process"),
                       "FAMILY_SEQUENTIAL_SCOPE")
    for index in originals.values():
        material(index)
    goal = declaration["goal"]
    require(type(goal) is dict and goal.get("kind") in ("all_times", "stopped"), "FAMILY_SEQUENTIAL_GOAL")
    stopped = goal["kind"] == "stopped"
    fields(goal, ("kind", "original") if stopped else ("kind",), "FAMILY_SEQUENTIAL_GOAL")
    if stopped:
        material(goal["original"])
    claim = declaration["claim"]
    sequential.check_predictable(claim, budget)
    risk = _q(report["global_risk"], budget)
    require(risk == _q(claim["risk"], budget), "FAMILY_REPORT_RISK")
    theorem = "at_registered_stop" if stopped else "all_times"
    premises = [
        "An exact interpretation of the original probability law, prior filtration and adapted real-valued process.",
        "Initial and filtration-conditional sub-Gaussian moments under the declared predictable schedule.",
        "Pointwise enclosure of the ideal process by the original numerical process at every time.",
    ]
    if stopped:
        premises.append("The original rule is a stopping time of the same filtration.")
    return {
        "goal": goal["kind"], "failure_upper": format_q(risk),
        "required_theorems": [
            "GeoLean.Statistics.PredictableSequenceSource.OriginalCertificate.original_documents",
            f"GeoLean.Statistics.PredictableSequenceSource.Certificate.{theorem}",
        ],
        "remaining_premises": premises,
    }


def check_dependent_risk_sources(declaration, material, budget):
    """Resolve a dependent risk declaration and add its unique marginal charges."""
    fields(declaration, ("law", "uses", "marginals", "maximum_risk"), "FAMILY_DEPENDENT_SCOPE")
    material(declaration["law"])
    uses, marginals = declaration["uses"], declaration["marginals"]
    require(type(uses) is list and uses and type(marginals) is list
            and len(uses) + len(marginals) <= budget.limits.objects, "FAMILY_DEPENDENT_EVENTS")
    used = {material(index) for index in uses}
    charges = {}
    total = Fraction(0)
    for row in marginals:
        entry = fields(row, ("event", "warrant", "risk"), "FAMILY_DEPENDENT_MARGINAL")
        event = material(entry["event"])
        material(entry["warrant"])
        risk = _q(entry["risk"], budget)
        require(event not in charges and 0 <= risk <= 1, "FAMILY_DEPENDENT_MARGINAL")
        charges[event] = risk
        total = budget.fraction(total + risk)
    require(used == charges.keys(), "FAMILY_DEPENDENT_EVENTS")
    maximum = _q(declaration["maximum_risk"], budget)
    require(total <= maximum <= 1, "FAMILY_DEPENDENT_BUDGET")
    return total, len(used), len(uses)


def _dependent(declaration, report, material, budget):
    total, distinct, ordered = check_dependent_risk_sources(declaration, material, budget)
    bounds = fields(report["report"], ("failure_upper", "success_lower"), "FAMILY_DEPENDENT_REPORT")
    success = budget.fraction(1 - total)
    require(_q(bounds["failure_upper"], budget) == total and _q(bounds["success_lower"], budget) == success,
            "FAMILY_REPORT_RISK")
    return {
        "unique_events": distinct, "ordered_uses": ordered, "failure_upper": format_q(total),
        "success_lower": format_q(success),
        "required_theorems": [
            "GeoLean.Statistics.DependentRiskSource.OriginalCertificate.original_documents",
            "GeoLean.Statistics.DependentRiskSource.OriginalCertificate.coverage",
        ],
        "remaining_premises": [
            "The original interpretations denote the same probability law and measurable events.",
            "Each original warrant proves the charged marginal on that law.",
        ],
    }


def _split_conformal(declaration, report, material, budget):
    fields(declaration, ("split", "procedure"), "FAMILY_CONFORMAL_SCOPE")
    split = fields(declaration["split"], ("law", "predictor", "training", "calibration", "test"),
                   "FAMILY_CONFORMAL_SCOPE")
    procedure = declaration["procedure"]
    conformal.check_claim(procedure, budget)
    training, calibration = split["training"], split["calibration"]
    count, rank = procedure["calibration_count"], procedure["rank"]
    require(type(training) is list and type(calibration) is list and len(calibration) == count
            and len(training) + count + 1 <= budget.limits.objects, "FAMILY_CONFORMAL_SPLIT")
    material(split["law"])
    material(split["predictor"])
    roles = [material(index) for index in (*training, *calibration, split["test"])]
    require(len(roles) == len(set(roles)), "FAMILY_CONFORMAL_DATA_REUSE")
    upper = _q(report["failure_upper"], budget)
    require(upper == _q(procedure["risk"], budget), "FAMILY_REPORT_RISK")
    return {
        "rank": rank, "finite_sample_failure_upper": format_q(Fraction(count + 1 - rank, count + 1)),
        "failure_upper": format_q(upper), "full_response_set": rank == count + 1,
        "required_theorems": [
            "GeoLean.Statistics.SplitConformalSource.OriginalRiskCertificate.original_documents",
            "GeoLean.Statistics.SplitConformalSource.RiskCertificate.conditional_coverage",
        ],
        "remaining_premises": [
            "The original split, fitted predictor, measurable residual scores and law have the registered interpretation.",
            "The exact residual scores are exchangeable under the original law with the declared calibration and test error enclosures.",
        ],
    }


_PROFILES = {
    "geolean-predictable-sequence-request/1": (
        "filtration-sequential/v1", "geolean-predictable-sequence-risk/1", "global_risk", _sequential),
    "geolean-dependent-risk-request/1": (
        "declared-dependence/v1", "geolean-dependent-risk-report/1", "report", _dependent),
    "geolean-split-conformal-request/1": (
        "exchangeable-split-conformal/v1", "geolean-split-conformal-risk/1", "failure_upper", _split_conformal),
}


def prepare_original_statistical_family(request_raw, report_raw, *, adopted_request_sha256, originals, budget=None):
    """Check one original request and report under its exact registered method profile."""
    budget = budget or Budget()
    limits = budget.limits
    require(type(request_raw) is bytes and type(report_raw) is bytes and isinstance(originals, Mapping),
            "FAMILY_ORIGINALS")
    require(len(request_raw) + len(report_raw) <= limits.bytes, "BYTE_LIMIT")
    request_pin, report_pin = raw_digest(request_raw), raw_digest(report_raw)
    require(request_pin == adopted_request_sha256, "FAMILY_SELECTION")
    request, report = decode(request_raw, limits), decode(report_raw, limits)
    require(type(request) is dict and type(request.get("format")) is str, "FAMILY_REQUEST_FORMAT")
    request_format = request["format"]
    if request_format == bounded_iid.CLAIM_FORMAT:
        certificate = bounded_iid.verify_certificate(report_raw, requested_claim=request_raw, budget=budget)
        method, declaration = "bounded-real-iid/v1", certificate.claim()
        profile = {
            "failure_upper": format_q(certificate.risk),
            "required_theorems": ["GeoLean.Statistics.BoundedIIDSource.replay_admitted_iff",
                                  "GeoLean.Statistics.BoundedIIDSource.replay_result_meaning"],
            "remaining_premises": list(bounded_iid.ASSUMPTIONS),
        }
    else:
        require(request_format in _PROFILES, "FAMILY_REQUEST_FORMAT")
        method, report_format, payload, prepare = _PROFILES[request_format]
        fields(request, ("format", "declaration"), "FAMILY_REQUEST")
        fields(report, ("format", "declaration", payload), "FAMILY_REPORT")
        require(report["format"] == report_format, "FAMILY_REPORT_FORMAT")
        declaration = request["declaration"]
        require(canonical(declaration, limits) == canonical(report["declaration"], limits), "FAMILY_SCOPE")
        read = original_reader(originals.__getitem__, frozenset((request_pin, report_pin)), prefix=PREFIX)

        def material(index):
            return verify_source_index(index, read, budget, prefix=PREFIX)

        profile = prepare(declaration, report, material, budget)
    return {
        "format": RESULT, "status": "OPEN", "method": method,
        "request_sha256": request_pin, "report_sha256": report_pin, "declaration": declaration, **profile,
        "formal_intake": "GEOLEAN-IN-W44-A01", "kernel_checked": False,
        "actual_study_sampling_established": False, "realized_target_membership_established": False,
    }


def prepare_registered_statistical_family(study_raw, request_raw, report_raw, *,
                                          adopted_study_sha256, originals, budget=None):
    """Prepare one formal claim for the exact adopted study and its sampling channel."""
    budget = budget or Budget()
    study = prepare_original_statistical_study(
        study_raw, adopted_request_sha256=adopted_study_sha256, originals=originals, budget=budget,
    )
    require(type(request_raw) is bytes and type(report_raw) is bytes, "FAMILY_ORIGINALS")
    require(len(study_raw) + len(request_raw) + len(report_raw) <= budget.limits.bytes, "BYTE_LIMIT")
    request_pin, report_pin = raw_digest(request_raw), raw_digest(report_raw)
    require(study["procedure_source"] == {"sha256": request_pin, "bytes": len(request_raw)}, "FAMILY_STUDY_SOURCE")
    if study["method"] == "supported-rare-event/v1":
        request = decode(request_raw, budget.limits)
        require(type(request) is dict and request.get("format") == IMPORTANCE_REQUEST, "FAMILY_REQUEST_FORMAT")
        method = prepare_original_importance_moment(
            request_raw, report_raw, adopted_request_sha256=request_pin, originals=originals, budget=budget,
        )
        require(method["profile"] == "conditional-risk", "FAMILY_STUDY_RISK_SCOPE")
        method["method"] = "supported-rare-event/v1"
        method["required_theorems"] = [method["required_theorem"]]
    else:
        method = prepare_original_statistical_family(
            request_raw, report_raw, adopted_request_sha256=request_pin, originals=originals, budget=budget,
        )
    require(method["method"] == study["method"], "FAMILY_STUDY_METHOD")
    require(method["required_theorems"][-1] == study["theorem_profile"], "FAMILY_STUDY_THEOREM")
    _check_study_correspondence(study, method)
    require(_q(method["failure_upper"], budget) <= _q(study["risk_charges"]["sampling"], budget),
            "FAMILY_STUDY_SAMPLING_RISK")
    return {
        "format": "scicert-registered-statistical-family-preparation/1", "status": "OPEN",
        "study_sha256": adopted_study_sha256, "request_sha256": request_pin, "report_sha256": report_pin,
        "study": study, "method_report": method,
        "expected_formal_scope": {
            "intake": "GEOLEAN-IN-W44-A01", "producer": "GL-W44-A01-HANDOFF",
            "declarations": method["required_theorems"], "study_scope": study["scope"],
            "original_request_sha256": request_pin, "original_report_sha256": report_pin,
            "analysis_law": study["conditioning"]["analysis_law"], "failure_upper": method["failure_upper"],
            "method_premises": method["remaining_premises"],
            "remaining_authority": [
                "Produce the candidate-bound original certificate, checked statements and independent scientific correspondence.",
                "Bind the original theorem claim and its probability law to the sampling warrant of this study.",
            ],
        },
        "kernel_checked": False, "sampling_warrant_established": False, "coverage_established": False,
        "realized_target_membership_established": False,
    }


def _check_study_correspondence(study, method):
    declaration = method["declaration"]
    family = method["method"]
    law = study["conditioning"]["analysis_law"]
    if family == "filtration-sequential/v1":
        require(declaration["originals"]["law"] == law, "FAMILY_STUDY_LAW")
        if declaration["goal"]["kind"] == "stopped":
            require(declaration["goal"]["original"] == study["execution"]["stopping"]["rule"], "FAMILY_STUDY_STOP")
        require(measure_type(declaration["claim"]["output_type"]) == measure_type(study["output_type"]),
                "FAMILY_STUDY_OUTPUT_TYPE")
    elif family == "declared-dependence/v1":
        require(declaration["law"] == law, "FAMILY_STUDY_LAW")
    elif family == "exchangeable-split-conformal/v1":
        require(declaration["split"]["law"] == law, "FAMILY_STUDY_LAW")
        require(measure_type(declaration["procedure"]["output_type"]) == measure_type(study["output_type"]),
                "FAMILY_STUDY_OUTPUT_TYPE")
    elif family == "supported-rare-event/v1":
        require(declaration["scope"]["target_law"] == law, "FAMILY_STUDY_LAW")
        require(measure_type(study["output_type"]) == ("difference", (0,) * 7, None),
                "FAMILY_STUDY_OUTPUT_TYPE")
