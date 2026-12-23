"""Join replayed training directions and independent observations by exact attempt."""

from ..core.codec import canonical, raw_digest


def _protected_comparison(entry, assessment, promotion, observation):
    checked = assessment.get("assessment") or {}
    decision = assessment.get("recorded_decision") or {}
    original = checked.get("promotion_originals") or {}
    origin = (observation or {}).get("statement") or {}
    governing = entry["scientific_protocol"] or {}
    report_pin = original.get("report_sha256")
    decision_matches = (
        bool(report_pin) and report_pin == origin.get("comparison_report_sha256") == promotion.get("report_sha256")
        and original.get("protocol_sha256") == promotion.get("protocol_sha256")
        and promotion.get("checkpoint") == entry["post"]
        and promotion.get("decision") == decision.get("status") in {"PROMOTED", "REJECTED"}
    )
    protected_scope = (
        governing.get("owner_attested_measured_study_adopted") is True
        and checked.get("protected_confirmation_checked") is True
        and checked.get("prospective_promotion_roster_matched") is True
        and checked.get("evaluation_observations_excluded_from_trainer_materials") is True
    )
    return {
        "report_sha256": report_pin,
        "protocol_sha256": original.get("protocol_sha256"),
        "scientific_protocol": governing.get("scientific_protocol"),
        "decision": decision.get("status"),
        "decision_original_bound": decision_matches,
        "protected_scope_replayed": protected_scope,
        "four_arm_compute_sha256": ((observation or {}).get("evaluation_compute") or {}).get("capture_sha256"),
    }


def review_observed_directed_execution(history, assessments, direction, transfer, promotion):
    """Correlate host-verified scoped evidence without inferring study validity."""
    authorized = direction.get("authorizations", {})
    observations = transfer["observations"]
    compared = {record["attempt"]: record for record in promotion["completed_reviews"]}
    attempts = []
    for entry, assessment in zip(history["attempts"], assessments, strict=True):
        key = entry["attempt"]
        authorization, observation = authorized.get(key), observations.get(key)
        is_terminal = entry["status"] != "pending"
        receipt = entry.get("receipt")
        observed = (observation or {}).get("statement") or {}
        identity = (observation or {}).get("human_direction")
        bound = (
            is_terminal and receipt is not None and authorization is not None and observation is not None
            and assessment["attempt"] == observed.get("attempt") == key
            and authorization["signed_at"] <= authorization["reservation"]
            and authorization["reservation"] == entry["opened_at"] == observed.get("opened_at")
            and observed.get("receipt") == receipt and observed.get("status") == entry["status"]
            and observed.get("pre") == entry["pre"] and observed.get("post") == entry["post"]
            and observed.get("training_counters") == entry["costs"]
        )
        protected = (
            _protected_comparison(entry, assessment, compared.get(key, {}), observation)
            if entry["status"] == "completed" else None
        )
        attempts.append({
            "attempt": key, "status": entry["status"], "failure_reason": entry.get("reason"),
            "pre": entry["pre"], "post": entry["post"], "receipt_sha256": receipt,
            "trace_sha256": observed.get("trace"),
            "direction_attestation_sha256": authorization["attestation"] if authorization is not None else None,
            "execution_observation_sha256": observation["envelope_sha256"] if observation is not None else None,
            "direction_and_observation_bound": bound,
            **({"human_direction": identity} if identity is not None and bound else {}),
            "protected_comparison": protected,
        })
    completed = [row["protected_comparison"] for row in attempts if row["status"] == "completed"]
    all_terminal_bound = bool(attempts) and all(row["direction_and_observation_bound"] for row in attempts)
    protected_bound = (
        all_terminal_bound and history["ancestry_current"] and len(completed) >= 2
        and all(row["decision_original_bound"] and row["protected_scope_replayed"]
                and row["four_arm_compute_sha256"] for row in completed)
    )
    return {
        "format": "scicert-rsi-observed-directed-execution/1",
        "subject_sha256": transfer["subject_sha256"],
        "host_approval_sha256": transfer["host_approval_sha256"],
        "candidate": transfer["candidate"],
        "evaluated_at": transfer["evaluated_at"],
        "execution_witness_trust_snapshot": transfer["trust_snapshot"],
        "direction_trust_snapshot": direction.get("trust"),
        "protected_transfer_sha256": raw_digest(canonical(transfer)),
        "promotion_review_sha256": raw_digest(canonical(promotion)),
        "attempts": attempts,
        "selected_attempt_evidence_bound": all_terminal_bound,
        "two_completed_protected_comparisons_bound": protected_bound,
        "human_identity_independently_verified": all_terminal_bound and all("human_direction" in row for row in attempts),
        "scientific_qualification_established": False,
        "production_authorized": False,
    }
