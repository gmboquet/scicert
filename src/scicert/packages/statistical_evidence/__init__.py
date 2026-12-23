"""Typed review of original statistical and inference evidence."""

import re

from scicert.core.codec import decode, raw_digest
from scicert.core.errors import require
from scicert.numerics.rational import rational

from ..evidence import original_bytes


NAME = "statistical_evidence"
VERSION = "1.0"
CONSTRUCTORS = {
    "conditioned_inference": ("request_digest", "result_digest", "target_kind", "diagnostic_digest"),
    "inference_evidence": ("request_digest", "result_digest", "target_kind"),
    "discovery_test": ("request_digest", "result_digest", "search_roster_digest", "scope", "mode", "alpha"),
    "optimization_search": ("request_digest", "result_digest", "feasible_class_digest",
                            "objective_digest", "direction", "requested_gap"),
    "streaming_decision": ("request_digest", "protocol_digest", "decision_id", "evidence_cutoff"),
    "finite_detection": ("request_digest", "claim", "minimum_effect", "alpha", "minimum_power"),
    "finite_equivalence": ("request_digest", "lower_margin", "upper_margin", "alpha", "minimum_power"),
    "dependent_meta_analysis": ("request_digest", "estimand_digest", "law_digest", "maximum_risk", "minimum_effect"),
    "measured_gain_arms": ("request_digest", "result_digest", "registration_digest"),
}
INFERENCE = set(CONSTRUCTORS)
VALIDATION = set()

_DIGEST = re.compile(r"sha256:[0-9a-f]{64}")
_CONDITIONED_TARGETS = ("posterior", "deterministic_inverse", "causal")
_EVIDENCE_TARGETS = ("observational", "learned")
_BINARY_PROFILES = ("finite_detection", "finite_equivalence")


def check_arguments(profile, value):
    fields = CONSTRUCTORS.get(profile)
    code = "STATISTICAL_EVIDENCE_ARGUMENTS"
    require(fields is not None and type(value) is dict and value.keys() - {"format"} == set(fields), code)
    for name in fields:
        item = value[name]
        if name == "diagnostic_digest" and item is None:
            continue
        if name.endswith("_digest"):
            require(type(item) is str and _DIGEST.fullmatch(item), code)
    if profile == "discovery_test":
        require(value["scope"] in ("local", "global") and value["mode"] in ("observed", "expected")
                and 0 <= rational(value["alpha"], 256) <= 1, code)
    elif profile == "optimization_search":
        require(value["direction"] in ("minimize", "maximize") and rational(value["requested_gap"], 256) >= 0,
                code)
    elif profile == "streaming_decision":
        cutoff = rational(value["evidence_cutoff"], 64)
        decision = value["decision_id"]
        require(cutoff.denominator == 1 and cutoff > 0 and type(decision) is str and 0 < len(decision) <= 256
                and all(32 <= ord(character) <= 126 for character in decision), code)
    elif profile in _BINARY_PROFILES:
        require(0 < rational(value["alpha"], 64) < 1 and 0 < rational(value["minimum_power"], 64) <= 1, code)
        if profile == "finite_detection":
            require(value["claim"] in ("logical_falsification", "absence")
                    and 0 < rational(value["minimum_effect"], 64) <= 1, code)
        else:
            require(0 < rational(value["lower_margin"], 64) < rational(value["upper_margin"], 64) < 1, code)
    elif profile == "dependent_meta_analysis":
        rational(value["minimum_effect"], 256)
        require(0 <= rational(value["maximum_risk"], 256) < 1, code)
    elif profile != "measured_gain_arms":
        targets = _CONDITIONED_TARGETS if profile == "conditioned_inference" else _EVIDENCE_TARGETS
        require(value["target_kind"] in targets, code)


def verify(profile, value, store, request):
    check_arguments(profile, value)
    request_pin = value["request_digest"]
    require(type(request) is bytes and raw_digest(request) == request_pin, "STATISTICAL_EVIDENCE_REQUEST")
    if profile == "streaming_decision":
        from scicert.evidence.streaming_review import review_issued_stream

        report = review_issued_stream(
            request, adopted_request_sha256=request_pin, originals=store.__getitem__,
            declared_protocol=value["protocol_digest"], declared_decision=value["decision_id"],
            declared_cutoff=int(rational(value["evidence_cutoff"], 64)),
        )
        return {"status": "OPEN", "request_sha256": request_pin, profile: report}
    selected = decode(request)
    require(type(selected) is dict, "STATISTICAL_EVIDENCE_REQUEST")
    if profile == "dependent_meta_analysis":
        from scicert.evidence.dependent_meta_analysis import review_dependent_meta_analysis

        require(all(value[name] == selected.get(role) for name, role in (
            ("estimand_digest", "estimand_sha256"), ("law_digest", "law_sha256"),
            ("maximum_risk", "maximum_risk"), ("minimum_effect", "minimum_effect"),
        )), "STATISTICAL_EVIDENCE_META_ANALYSIS_TARGET")
        report = review_dependent_meta_analysis(request, adopted_digest=request_pin, originals=store.__getitem__)
        return {"status": "OPEN", "request_sha256": request_pin, profile: report}
    if profile in _BINARY_PROFILES:
        require(all(value[field] == selected.get(field) for field in CONSTRUCTORS[profile] if field != "request_digest"),
                "STATISTICAL_EVIDENCE_BINARY_TARGET")
        if profile == "finite_detection":
            from scicert.evidence.finite_detection_conclusion import review_finite_detection_conclusion as review
        else:
            from scicert.evidence.finite_equivalence_conclusion import review_finite_equivalence_conclusion as review

        return {"status": "OPEN", "request_sha256": request_pin,
                profile: review(request, adopted_digest=request_pin, originals=store)}
    result = original_bytes(store, value["result_digest"], error_code="STATISTICAL_EVIDENCE_RESULT", nonempty=True)
    options = {"adopted_request_sha256": request_pin, "originals": store.__getitem__}
    if profile == "measured_gain_arms":
        from scicert.evidence.measured_gain_arms import review_original_measured_gain

        report = review_original_measured_gain(request, result, request_pin=request_pin,
                                               registration_pin=value["registration_digest"],
                                               originals=store.__getitem__)
    elif profile == "discovery_test":
        from scicert.evidence.discovery_significance import prepare_original_discovery

        scope, mode, roster = (selected.get(key) for key in ("scope", "mode", "search_roster"))
        require(all(type(role) is dict for role in (scope, mode, roster))
                and scope.get("kind") == value["scope"] and mode.get("kind") == value["mode"]
                and roster.get("sha256") == value["search_roster_digest"]
                and rational(selected.get("alpha"), 256) == rational(value["alpha"], 256),
                "STATISTICAL_EVIDENCE_DISCOVERY_TARGET")
        report = prepare_original_discovery(request, result, **options)
    elif profile == "optimization_search":
        from scicert.evidence.optimization_search import prepare_original_optimization

        report = prepare_original_optimization(request, result, **options)
        target = report["target"]
        require(target["feasible_class"]["sha256"] == value["feasible_class_digest"]
                and target["objective"]["sha256"] == value["objective_digest"]
                and target["direction"] == value["direction"]
                and rational(target["requested_gap"], 256) == rational(value["requested_gap"], 256),
                "STATISTICAL_EVIDENCE_OPTIMIZATION_TARGET")
    else:
        target = selected.get("target")
        require(type(target) is dict and target.get("kind") == value["target_kind"], "STATISTICAL_EVIDENCE_TARGET")
        if profile == "conditioned_inference":
            from scicert.evidence.inference_diagnostics import prepare_original_inference

            diagnostic = value["diagnostic_digest"]
            if diagnostic is not None:
                options["diagnostic_raw"] = original_bytes(
                    store, diagnostic, error_code="STATISTICAL_EVIDENCE_DIAGNOSTIC", nonempty=True,
                )
            report = prepare_original_inference(request, result, **options)
        else:
            from scicert.evidence.inference_diagnostics import prepare_original_inference_evidence

            report = prepare_original_inference_evidence(request, result, **options)
    return {"status": "OPEN", "request_sha256": request_pin, profile: report}
