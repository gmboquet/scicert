"""Join observed matched-arm executions to existing reward and promotion decisions."""

from dataclasses import replace

from ..campaign import promotion
from ..core.codec import canonical, decode, raw_digest
from ..core.errors import require
from ..numerics.rational import rational
from .rsi_acceptance import _current, _datasets, _directions, _selection
from .rsi_acceptance_host import APPROVAL_LIMITS, open_rsi_stage_inputs
from .rsi_transfer import ExecutionObservations, _observe
from .statistical_decision_review import _candidate, _host_context, _reserve


SELECTION = "scicert-production-measured-gain-selection/1"
RESULT = "scicert-production-measured-gain-result/1"
_CODE = "PRODUCTION_MEASURED_GAIN"
_PINS = ("host_approval", "attempt", "promotion_protocol", "verifier_report", "fit_dataset", "fit_record")


def _review_snapshot(host, selected, candidate, trust, now, max_age):
    unavailable = trust.withdrawn | trust.advisories
    campaign_trust = host.campaign_trust or trust
    require(all(trust.issuers.get(key) == item for key, item in campaign_trust.issuers.items()), _CODE + "_ISSUERS")
    current = _current(campaign_trust, unavailable, now, max_age)
    subject = _selection(host, candidate, unavailable)
    options = {"trust": current, "now": now, "max_age": max_age}
    checkpoint_options = dict(options, checkpoints=host.checkpoints)
    attempt, protocol = (selected[role] for role in ("attempt", "promotion_protocol"))
    history = host.updates.audit(subject["campaign"], **checkpoint_options)
    entries = [row for row in history["attempts"] if row["attempt"] == attempt]
    require(len(entries) == 1 and history["ancestry_current"], _CODE + "_ATTEMPT")
    entry, = entries
    require(entry["status"] == "completed" and entry["post"] == subject["checkpoint"]
            and selected["fit_dataset"] in entry["datasets"], _CODE + "_ATTEMPT")
    governing = entry["scientific_protocol"]
    require(type(governing) is dict and (governing["data_origin"] == "synthetic"
                                        or governing.get("owner_attested_measured_study_adopted") is True)
            and (governing["campaign"], governing["generation"]) == (subject["campaign"], subject["generation"]),
            _CODE + "_SCIENTIFIC_SCOPE")

    gate = host.updates.gate
    audit = gate.audit(protocol)
    plan = decode(audit["protocol_bytes"])
    decision = audit["decision"]
    require(type(decision) is dict and decision["status"] in ("PROMOTED", "REJECTED")
            and plan["format"] in (promotion.EXECUTED_FORMAT, promotion.identification_promotion.FORMAT)
            and (plan["campaign"], plan["baseline"], plan["candidate"]) == (subject["campaign"], entry["pre"], entry["post"])
            and type(audit["report_bytes"]) is bytes
            and raw_digest(audit["report_bytes"]) == selected["verifier_report"], _CODE + "_REPORT")
    report = decode(audit["report_bytes"])
    assessment = host.updates.assess(attempt, protocol, ablation=host.ablations.get(attempt), **checkpoint_options)
    require((assessment["report"], assessment["promotion_status"], assessment["promotion_scores"])
            == (decision["report"], decision["status"], decision["scores"])
            and assessment["promotion_originals"]["report_sha256"] == selected["verifier_report"], _CODE + "_REPORT")
    require(assessment["protected_confirmation_checked"] and assessment["prospective_promotion_roster_matched"]
            and assessment["evaluation_observations_excluded_from_trainer_materials"]
            and (assessment["ablation_bound_in_all_case_feedback"]
                 or assessment.get("decision_harnesses_independently_executed") is True)
            and (plan["format"] == promotion.EXECUTED_FORMAT
                 or assessment.get("decision_harnesses_independently_executed") is True)
            and unavailable.isdisjoint({*decision["authority_dependencies"], *promotion.original_dependencies(plan)}),
            _CODE + "_PROTECTED_COMPARISON")
    if plan["format"] == promotion.EXECUTED_FORMAT:
        require(assessment["promotion_scores"]["observed_comparison"]["checkpoint_inference_independently_executed"]
                is True, _CODE + "_PROTECTED_COMPARISON")
    effects = assessment["factorial_mean_utility_differences"]
    require(type(effects) is dict, _CODE + "_PROTECTED_COMPARISON")
    both_gain = all(rational(effects["checkpoint_gain_" + harness + "_harness"]) > 0
                    for harness in ("reference", "alternate"))

    # The observer uses the exact durable comparison report, not a report supplied by this selector.
    measured = host.execution_observations
    require(type(measured) is ExecutionObservations and type(measured.attestations) is dict
            and attempt in measured.attestations, _CODE + "_OBSERVATION")
    observed_host = replace(host, execution_observations=replace(measured, attestations={attempt: measured.attestations[attempt]}))
    direction = _directions(host, subject, history, current, now, max_age) if host.direction is not None else {}
    observations = _observe(observed_host, subject, [entry], direction, _current(trust, unavailable, now, max_age), now,
                            {attempt: (audit, plan)})
    observation = observations[attempt]
    require("evaluation_compute" in observation
            and observation["statement"]["comparison_report_sha256"] == selected["verifier_report"], _CODE + "_MEASURED_ARMS")

    # Re-admit from the verifier-owned original fit release. Any database writes by the
    # existing dataset API affect only the disposable copy opened by this consumer.
    fit_dataset, fit_record = (selected[role] for role in ("fit_dataset", "fit_record"))
    datasets, members = _datasets(host, subject, [fit_dataset], unavailable, now, max_age)
    rows = [row for row in datasets[fit_dataset] if row["record"] == fit_record]
    require(len(rows) == 1 and fit_record in members, _CODE + "_FIT_RECORD")
    admission, = rows
    fit = decode(members[fit_record])
    reward = fit["reward_eligibility"]
    require(governing["request_digest"] in admission["request"]
            and governing["reward_contract_digest"] in admission["contract"]
            and reward["eligible"] is True and reward["reward_event_id"] == selected["reward_event"], _CODE + "_REWARD")
    require(fit["exposure"]["partition"] == "fit", _CODE + "_REWARD")

    decisions = gate.decisions(subject["campaign"])
    matches = [row for row in decisions if row["protocol"] == protocol]
    require(matches == [decision], _CODE + "_DURABLE_DECISION")
    head = gate.current(subject["campaign"], **options)
    require(assessment["currently_selected"] == (head["checkpoint"] == entry["post"]), _CODE + "_DURABLE_DECISION")
    current_selected = decision["status"] == "PROMOTED" and assessment["currently_selected"] and head["usable"]
    return {
        "status": "OPEN", "subject_sha256": host.adopted_digest, "attempt": attempt,
        "execution_observation": observation,
        "scientific_validity": {"status": "OPEN", "adopted_protocol": governing["scientific_protocol"],
                                "data_origin": governing["data_origin"],
                                "owner_attested_measured_study_adopted": governing["owner_attested_measured_study_adopted"],
                                "protected_confirmation_checked": True,
                                "owner_accuracy": assessment["owner_absolute_accuracy"]},
        "improvement": {"verifier_report_sha256": selected["verifier_report"], "report_subject": decision["report"],
                        "budget": report["baseline_budget"], "case_count": len(report["rows"]),
                        "scores": assessment["promotion_scores"], "paired_harness_effects": effects,
                        "scoped_positive_gain_both_harnesses": both_gain},
        "reward": {"status": "CURRENT_ADMISSION_RECONSTRUCTED", "reward_event": selected["reward_event"],
                   "fit_dataset": fit_dataset, "source_admission": admission, "credit_granted": False},
        "checkpoint": {"durable_decision": decision, "current_head": head,
                       "candidate_currently_selected": current_selected, "transition_applied_by_review": False},
    }


def review_production_measured_gain(selection, *, adopted_digest, trust_raw, trust_sha256, host_approval_raw,
                                    host_approval_sha256, host_original_directory, now, max_age, native_backend=None):
    """Review a pre-existing measured comparison through immutable original snapshot inputs."""
    selected, trust, read, occupied = _host_context(
        selection, SELECTION, (*_PINS, "reward_event"), adopted_digest=adopted_digest, trust_raw=trust_raw,
        trust_sha256=trust_sha256, original={host_approval_sha256: host_approval_raw}.__getitem__, now=now,
        max_age=max_age, prefix=_CODE,
    )
    _reserve([selected[key] for key in _PINS], occupied, _CODE)
    require((trust.withdrawn | trust.advisories).isdisjoint(selected[key] for key in _PINS), _CODE + "_RESTRICTED")
    reward_event = selected["reward_event"]
    require(type(reward_event) is str and 0 < len(reward_event) <= 256
            and reward_event not in trust.withdrawn | trust.advisories, _CODE + "_REWARD")
    require(selected["host_approval"] == host_approval_sha256, _CODE + "_HOST_APPROVAL")
    candidate = {"source_digest": selected["candidate"]["checker_build"],
                 "build_digest": selected["candidate"]["checker_build"],
                 "registry_digest": selected["candidate"]["registry_digest"]}
    with open_rsi_stage_inputs(host_original_directory, read(host_approval_sha256, APPROVAL_LIMITS.bytes),
                               host_approval_sha256, candidate=candidate, trust=trust, now=now, max_age=max_age,
                               backend=native_backend) as host:
        reviewed = _review_snapshot(host, selected, candidate, trust, now, max_age)
    require(selected["candidate"] == _candidate(), _CODE + "_CANDIDATE")
    return {"format": RESULT, "selection_sha256": adopted_digest, "host_approval_sha256": host_approval_sha256,
            "candidate": selected["candidate"], "current_trust_sha256": trust_sha256, **reviewed}
