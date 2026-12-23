"""Fresh kernel replay of a retained joint-identification receipt."""
from scicert.core.codec import canonical, raw_digest
from scicert.core.errors import require
from scicert.core.lean_bridge import LeanInstallation

from .certificates import decode_diagnostic_document
from .joint_identification_native import certify

_NATIVE_FIELDS = (
    "accepted", "kernel_checked", "per_input_kernel_proof", "checker_build", "registry",
    "method_sources", "helper_sources", "proof_source_sha256", "method_audits", "input_audits",
)


def paired_assessment_status(arms):
    """Return the paired utility status, or None for a malformed assessment."""
    if type(arms) is not dict or arms.keys() != {"baseline", "candidate"}:
        return None
    for arm in arms.values():
        if (type(arm) is not dict or arm.keys() != {"answer", "criterion_satisfied", "task_utility"}
                or type(arm["answer"]) is not dict or type(arm["criterion_satisfied"]) is not bool):
            return None
    if all(type(arm["task_utility"]) is str for arm in arms.values()):
        return "SCORED"
    if all(arm["task_utility"] is None and arm["criterion_satisfied"] is False for arm in arms.values()):
        return "UNASSESSABLE"
    return None


def _claim(receipt):
    require(type(receipt) is dict, "JOINT_IDENTIFICATION_REPLAY_FORMAT")
    native = receipt.get("native")
    require(type(native) is dict and all(key in native for key in _NATIVE_FIELDS)
            and type(native.get("proof_environment")) is dict
            and "manifest_sha256" in native["proof_environment"], "JOINT_IDENTIFICATION_REPLAY_FORMAT")
    return canonical({
        "claim": {key: value for key, value in receipt.items() if key != "native"},
        "kernel": {key: native[key] for key in _NATIVE_FIELDS},
        "environment": native["proof_environment"]["manifest_sha256"],
    })


def replay(source, request, *, receipt, binding, adopted_digest, attachments, installation, proof_path,
           dependencies=(), budget=None, stratigraphic_posterior=False, released_control=None, decision=None):
    """Check originals in a fresh kernel session and match the retained scientific claim."""
    require(isinstance(installation, LeanInstallation), "UNSUPPORTED_LEAN_BACKEND")
    require(type(source) is bytes and type(request) is bytes, "JOINT_IDENTIFICATION_REQUEST_DIGEST")
    retained = decode_diagnostic_document(receipt)
    expected = _claim(retained)
    require(retained.get("source_sha256") == raw_digest(source) and retained.get("binding") == binding
            and retained.get("adopted_request_sha256") == adopted_digest == raw_digest(request)
            and retained["native"]["proof_environment"]["manifest_sha256"] == installation.proof_environment.identity,
            "JOINT_IDENTIFICATION_REPLAY_INPUTS")
    require(released_control is None or stratigraphic_posterior, "STRATIGRAPHIC_POSTERIOR_REPLAY_RELEASE")
    from . import prospective_proxy_native
    check, extra = certify, {}
    decision_flag = "original_reading_conflict_decision_utilities_kernel_checked"
    classifier_fields = {
        "scicert-native-coupled-calibration-mixture-posterior/3": (
            "original_probability_range_decision_utilities_kernel_checked", "probability_decision_status"),
        "scicert-native-coupled-calibration-mixture-posterior/4": (
            "original_probability_range_decision_utilities_kernel_checked", "probability_decision_status"),
        "scicert-native-coupled-calibration-mixture-posterior/5": (
            "original_probability_range_decision_utilities_kernel_checked", "probability_decision_status"),
        "scicert-native-coupled-threshold-passage/1": (
            "original_threshold_passage_decision_utilities_kernel_checked", "passage_decision_status"),
        "scicert-native-coupled-guarded-response/1": (
            "original_guarded_response_decision_utilities_kernel_checked", "guarded_decision_status"),
        "scicert-native-coupled-guarded-epoch/1": (
            "original_guarded_epoch_decision_utilities_kernel_checked", "guarded_epoch_decision_status"),
    }
    labels = {k for fields in classifier_fields.values() for k in fields}
    epoch_fields = {"decision_quantity", "decision_unit"}
    decision_fields = labels | epoch_fields | {decision_flag, "decision_task_sha256", "decision_assessment_sha256",
                                               "decision_assessment_status"}
    if decision is None:
        require(decision_fields.isdisjoint(retained), "JOINT_IDENTIFICATION_REPLAY_DECISION_INPUTS",
                "A graded receipt requires its original decision task and paired assessment")
    elif type(retained.get("format")) is str and retained["format"] in classifier_fields:
        from scicert.core.budget import Budget, Limits

        native_format = retained["format"]
        classification, _ = classifier_fields[native_format]
        required = (classification,)
        if native_format == "scicert-native-coupled-calibration-mixture-posterior/3":
            from . import calibration_probability_decision_native as grading
            required += ("original_probability_range_kernel_checked", "probability_range_attainment_kernel_checked")
        elif native_format in ("scicert-native-coupled-calibration-mixture-posterior/4",
                                "scicert-native-coupled-calibration-mixture-posterior/5"):
            from . import calibration_chronology_native as driver, calibration_probability_decision_native as grading
            required += (driver.FAMILY_CLAIM, driver.RANGE_CLAIM)
            if native_format == "scicert-native-coupled-calibration-mixture-posterior/5":
                from . import calibration_chronology_refinement_native as refined
                required += refined.CLAIMS
        elif native_format == "scicert-native-coupled-guarded-epoch/1":
            from . import coupled_guarded_epoch_decision_native as grading
            finding = retained.get("finding")
            require(type(finding) is dict, "JOINT_IDENTIFICATION_REPLAY_DECISION_INPUTS")
            required += grading.science_flags(finding)
        else:
            required += ("original_threshold_guard_kernel_checked", "original_fitted_threshold_envelopes_kernel_checked",
                         "original_first_attainment_kernel_checked", "original_passage_classification_kernel_checked",
                         "original_dated_reading_error_bounds_kernel_checked")
            if native_format == "scicert-native-coupled-guarded-response/1":
                from . import coupled_guarded_decision_native as grading
                required += ("original_guarded_response_kernel_checked", "original_pretrigger_readings_kernel_checked",
                             "original_terminal_response_enclosure_kernel_checked", "original_terminal_branch_cover_kernel_checked")
            else:
                from . import coupled_threshold_decision_native as grading
        incompatible = labels.difference(classifier_fields[native_format])
        if native_format != "scicert-native-coupled-guarded-epoch/1":
            incompatible.update(epoch_fields)
        finding = retained.get("finding")
        require(not stratigraphic_posterior and released_control is None and decision_flag not in retained
                and incompatible.isdisjoint(retained) and type(finding) is dict and "diagnostic" not in finding
                and all(retained.get(field) is True for field in required) and type(retained["native"]["input_audits"]) is dict,
                "JOINT_IDENTIFICATION_REPLAY_DECISION_INPUTS")
        adopted = grading.receipt(decision, finding, retained["native"]["input_audits"], budget or Budget(Limits(seconds=installation.timeout)))
        require(all(k in retained and retained[k] == v for k, v in adopted.items()), "JOINT_IDENTIFICATION_REPLAY_DECISION_INPUTS")
        extra["decision"] = decision
    else:
        require(not stratigraphic_posterior and released_control is None
                and retained.get("format") == "scicert-native-coupled-history-set/2"
                and (labels | epoch_fields).isdisjoint(retained)
                and retained.get("original_reading_subset_conflict_kernel_checked") is True
                and retained.get(decision_flag) is True, "JOINT_IDENTIFICATION_REPLAY_DECISION_INPUTS")
        require(type(decision) is tuple and len(decision) == 2 and type(decision[0]) is bytes,
                "JOINT_IDENTIFICATION_REPLAY_DECISION_INPUTS")
        task, arms = decision
        finding = retained.get("finding")
        from scicert.policy.reading_conflict_decisions import STATUSES
        require(type(finding) is dict and "diagnostic" not in finding
                and finding.get("result_kind") in ("exact-attainable-set", "outer-enclosure")
                and type(finding.get("reading_conflict")) is dict, "JOINT_IDENTIFICATION_REPLAY_DECISION_INPUTS")
        verdict = finding["reading_conflict"].get("status")
        require(verdict in (*STATUSES, "unresolved"), "JOINT_IDENTIFICATION_REPLAY_DECISION_INPUTS")
        status = "UNASSESSABLE" if verdict == "unresolved" else "SCORED"
        # Earlier settled receipts omitted the status. The fresh claim must still match the retained one exactly.
        require(paired_assessment_status(arms) == status
                and retained.get("decision_assessment_status", "SCORED") == status,
                "JOINT_IDENTIFICATION_REPLAY_DECISION_INPUTS", "Decision assessment differs from the reading verdict")
        require(retained.get("decision_task_sha256") == raw_digest(task)
                and retained.get("decision_assessment_sha256") == raw_digest(canonical(arms, budget.limits if budget else None)),
                "JOINT_IDENTIFICATION_REPLAY_DECISION_INPUTS", "Decision task or paired assessment differs from the receipt")
        extra["decision"] = decision
    if stratigraphic_posterior:
        from . import stratigraphic_posterior_native as posterior
        require(retained.get("format") in (posterior.FORMAT, posterior.COUPLED_FORMAT),
                "STRATIGRAPHIC_POSTERIOR_REPLAY_FORMAT")
        if released_control is not None:
            require(type(released_control) is tuple and len(released_control) == 2
                    and retained.get("released_control") == {"id": released_control[0], "source": released_control[1]},
                    "STRATIGRAPHIC_POSTERIOR_REPLAY_RELEASE")
            extra["released_control"] = released_control
        else:
            require("released_control" not in retained, "STRATIGRAPHIC_POSTERIOR_REPLAY_RELEASE")
        check = posterior.certify
    elif retained.get("format") == prospective_proxy_native.FORMAT and "release_sha256" in retained:
        check = prospective_proxy_native.certify_release
        extra["released"] = retained["release_sha256"]
    fresh = check(source, request, binding=binding, adopted_digest=adopted_digest, attachments=attachments,
                  installation=installation, proof_path=proof_path, dependencies=dependencies, budget=budget, **extra)
    require(_claim(fresh) == expected, "JOINT_IDENTIFICATION_REPLAY_MISMATCH")
    return fresh
