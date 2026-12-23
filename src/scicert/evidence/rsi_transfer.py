"""Protected transfer and independently observed compute from a replayed campaign."""
from dataclasses import dataclass

from ..campaign import forward_proof, scientific_transfer
from ..campaign.promotion import _restore
from ..campaign.trainer_updates import ARM_FIELDS, COUNTERS
from ..core.budget import Budget
from ..core.codec import canonical, decode, raw_digest
from ..core.errors import VerificationError, require
from .attestations import attestation_dependencies, require_independent_reviewer, verify_attestation
from .geolean_handoff_common import original_reader, verify_source_index


OBSERVATION_FORMAT = "scicert-rsi-execution-observation/1"
MEASURED_OBSERVATION_FORMAT = "scicert-rsi-execution-observation/2"
HUMAN_DIRECTION_OBSERVATION_FORMAT = "scicert-rsi-execution-observation/3"
EVALUATION_COMPUTE_FORMAT = "scicert-rsi-evaluation-compute/1"
RESULT_FORMAT = "scicert-rsi-protected-transfer-review/1"
EVALUATION_COUNTERS = ("inference", "tools")
EVALUATION_TIME_COUNTERS = ("wall_ms", "cpu_ms", "accelerator_ms")
_COMPUTE_CODE = "RSI_TRANSFER_EVALUATION_COMPUTE"


@dataclass(frozen=True)
class ExecutionObservations:
    """Host-selected witness and original signatures over recorded executions."""
    observer: str
    attestations: dict
    attachments: dict


def _digest(value):
    return raw_digest(canonical(value))


def witnessed_human_direction(*, director, director_key_sha256, direction_attestation_sha256, witnessed_at):
    """The execution observer identified the human and witnessed issuance of this direction."""
    return {"method": "IN_PERSON_IDENTITY_AND_DIRECTION", "director": director,
            "director_key_sha256": director_key_sha256, "direction_attestation_sha256": direction_attestation_sha256,
            "witnessed_at": witnessed_at}


def execution_observation(subject_sha256, subject, entry, originals, report_raw, usage, *,
                          evaluation_compute=None, human_direction=None):
    """Name the exact run and case resource measurements the observer signs."""
    draft = decode(originals["request"])
    statement = {
        "format": OBSERVATION_FORMAT, "subject_sha256": subject_sha256,
        "candidate": subject["candidate"], "campaign": subject["campaign"], "generation": subject["generation"],
        "attempt": entry["attempt"], "pre": entry["pre"], "post": entry["post"], "status": entry["status"],
        "environment": draft["environment"], "opened_at": entry["opened_at"],
        "terminal_at": originals["envelope"]["issued_at"], "receipt": raw_digest(originals["receipt"]),
        "trace": raw_digest(originals["trace"]), "training_counters": entry["costs"],
        "comparison_report_sha256": raw_digest(report_raw) if report_raw is not None else None,
        "case_usage": usage,
    }
    if evaluation_compute is not None:
        require(type(evaluation_compute) is bytes and evaluation_compute and report_raw is not None, _COMPUTE_CODE)
        statement["format"] = MEASURED_OBSERVATION_FORMAT
        statement["evaluation_compute"] = {
            "sha256": raw_digest(evaluation_compute), "bytes": len(evaluation_compute),
        }
    if human_direction is not None:
        statement["format"] = HUMAN_DIRECTION_OBSERVATION_FORMAT
        statement["human_direction"] = human_direction
    return statement


def _check_case_usage(usage, report, protocol):
    code = "RSI_TRANSFER_COMPARISON_RESOURCES"
    if report is None:
        require(usage == {}, code)
        return
    cases = {row["case"] for row in report["rows"]}
    require(type(usage) is dict and set(usage) == cases, code)
    budgets = {"inference": protocol["inference_budget"], "tools": protocol["tool_budget"]}
    for case, arms in usage.items():
        require(type(arms) is dict and set(arms) == set(ARM_FIELDS), code, case)
        for counters in arms.values():
            require(type(counters) is dict and counters.keys() == budgets.keys() and
                    all(type(amount) is int and 0 <= amount <= budgets[name] for name, amount in counters.items()), code, case)
        for harness in ("reference", "alternate"):
            require(all(arms[f"candidate_{harness}"][name] <= arms[f"baseline_{harness}"][name] for name in budgets), code, case)


def _check_evaluation_compute(raw, report, report_sha256, entry, draft, read, budget):
    code = _COMPUTE_CODE
    capture = decode(raw)
    require(type(capture) is dict and capture.keys() == {
        "format", "attempt", "comparison_report_sha256", "environment", "case_compute",
    } and capture["format"] == EVALUATION_COMPUTE_FORMAT
            and capture["attempt"] == entry["attempt"] and capture["comparison_report_sha256"] == report_sha256, code)
    environment = verify_source_index(capture["environment"], read, budget, prefix=code)
    measured = capture["case_compute"]
    require(type(measured) is dict and measured.keys() == {row["case"] for row in report["rows"]}, code)
    for case, arms in measured.items():
        require(type(arms) is dict and arms.keys() == set(ARM_FIELDS), code, path=case)
        for arm, counters in arms.items():
            checkpoint, harness = arm.split("_")
            require(type(counters) is dict and counters.keys() == {"checkpoint", "harness", *EVALUATION_TIME_COUNTERS}
                    and counters["checkpoint"] == report[checkpoint] and counters["harness"] == draft[harness + "_harness"]
                    and all(type(counters[field]) is int and counters[field] >= 0 for field in EVALUATION_TIME_COUNTERS),
                    code, path=case + "/" + arm)
    return {"capture_sha256": raw_digest(raw), "environment_sha256": environment,
            "case_compute": measured}


def _observe(host, subject, finished, direction, witness_trust, now, compare):
    selected = host.execution_observations
    code = "RSI_TRANSFER_EXECUTION_OBSERVATIONS_REQUIRED"
    require(type(selected) is ExecutionObservations and type(selected.observer) is str and
            type(selected.attestations) is dict and type(selected.attachments) is dict, code)
    require(set(selected.attestations) == {entry["attempt"] for entry in finished} and bool(finished),
            "RSI_TRANSFER_OBSERVATION_COVERAGE")
    issuers = witness_trust.issuers
    observer = issuers.get(selected.observer)
    require(observer and "origin" in observer["purposes"] and observer["valid_from"] <= now <= observer["valid_until"],
            "RSI_TRANSFER_OBSERVER_AUTHORITY")
    withdrawn = witness_trust.withdrawn | witness_trust.advisories
    observations = {}
    capture_budget = Budget()
    read_capture = original_reader(selected.attachments.__getitem__, set(), prefix=_COMPUTE_CODE)
    for entry in finished:
        key = entry["attempt"]
        originals = host.updates.evidence(key)
        draft = decode(originals["request"])
        audit, protocol = compare.get(key, (None, None))
        people = {draft["trainer"]}
        if host.direction is not None:
            people.add(host.direction.director)
        if protocol is not None:
            people.update(protocol[role] for role in ("adopter", "producer", "evaluator", "reviewer"))
        require(people <= issuers.keys(), "RSI_TRANSFER_OBSERVER_AUTHORITY")
        require_independent_reviewer(issuers, selected.observer, *people)
        attestation = selected.attestations[key]
        require(type(attestation) is dict and attestation.get("signer_id") == selected.observer,
                "RSI_TRANSFER_OBSERVER_AUTHORITY")
        body = verify_attestation(attestation, selected.attachments, issuers, subject=key, purpose="origin",
                                  evaluation_time=now, withdrawn=withdrawn)
        require(type(body) is dict and "case_usage" in body, "RSI_TRANSFER_OBSERVATION_BINDING")
        report_raw = audit["report_bytes"] if audit is not None else None
        capture = None
        if "evaluation_compute" in body:
            pin = verify_source_index(body["evaluation_compute"], read_capture, capture_budget, prefix=_COMPUTE_CODE)
            capture = read_capture(pin)
        identity = None
        if "human_direction" in body:
            identity_code = "RSI_TRANSFER_HUMAN_DIRECTION_BINDING"
            authorized = direction.get("authorizations", {}).get(key)
            require(host.direction is not None and authorized is not None, identity_code)
            director = host.direction.director
            issuer = issuers[director]
            require(authorized["director"] == director
                    and host.direction.trust.issuers.get(director) == issuer, identity_code)
            identity = witnessed_human_direction(
                director=director, director_key_sha256=raw_digest(bytes.fromhex(issuer["public_key"])),
                direction_attestation_sha256=authorized["attestation"], witnessed_at=authorized["signed_at"],
            )
            require(type(body["human_direction"]) is dict and type(body["human_direction"].get("witnessed_at")) is int
                    and body["human_direction"] == identity, identity_code)
        expected = execution_observation(host.adopted_digest, subject, entry, originals, report_raw, body["case_usage"],
                                         evaluation_compute=capture, human_direction=identity)
        issued = attestation["issued_at"]
        compared_at = audit["signed_report"]["envelope"]["issued_at"] if report_raw is not None else 0
        require(body == expected and issued >= max(expected["terminal_at"], compared_at), "RSI_TRANSFER_OBSERVATION_BINDING")
        dependencies = {host.adopted_digest, expected["receipt"], expected["trace"], expected["comparison_report_sha256"],
                        _digest(attestation), raw_digest(bytes.fromhex(observer["public_key"]))}
        if identity is not None:
            dependencies.update((identity["director_key_sha256"], identity["direction_attestation_sha256"]))
        report = decode(report_raw) if report_raw is not None else None
        measured = None
        if capture is not None:
            measured = _check_evaluation_compute(capture, report, expected["comparison_report_sha256"],
                                                 entry, draft, read_capture, capture_budget)
            dependencies.update((measured["capture_sha256"], measured["environment_sha256"]))
        require(dependencies.isdisjoint(withdrawn), "RSI_TRANSFER_OBSERVATION_WITHDRAWN")
        _check_case_usage(body["case_usage"], report, protocol)
        observations[key] = {"envelope_sha256": _digest(attestation), "observed_at": issued,
                             "dependencies": sorted(item for item in dependencies | attestation_dependencies(attestation, observer)
                                                    if item is not None), "statement": body,
                             **({"human_direction": identity} if identity is not None else {}),
                             **({"evaluation_compute": measured} if measured is not None else {})}
    return observations


def _resource_totals(observations):
    """Count witnessed terminal training and the arms of each witnessed comparison."""
    if not observations:
        return None
    training = dict.fromkeys(COUNTERS, 0)
    by_arm = {arm: dict.fromkeys(EVALUATION_COUNTERS, 0) for arm in ARM_FIELDS}
    compute = {arm: dict.fromkeys(EVALUATION_TIME_COUNTERS, 0) for arm in ARM_FIELDS}
    measured_comparisons = 0
    comparisons = cases = 0
    for observation in observations.values():
        statement = observation["statement"]
        for counter in COUNTERS:
            training[counter] += statement["training_counters"][counter]
        comparisons += statement["comparison_report_sha256"] is not None
        cases += len(statement["case_usage"])
        measured = observation.get("evaluation_compute")
        if measured is not None:
            measured_comparisons += 1
        for case, arms in statement["case_usage"].items():
            for arm, counts in arms.items():
                for counter in EVALUATION_COUNTERS:
                    by_arm[arm][counter] += counts[counter]
                if measured is not None:
                    for counter in EVALUATION_TIME_COUNTERS:
                        compute[arm][counter] += measured["case_compute"][case][arm][counter]
    evaluation = None
    if comparisons:
        evaluation = {
            "comparisons": comparisons, "cases": cases, "by_arm": by_arm,
            "total": {counter: sum(counts[counter] for counts in by_arm.values())
                      for counter in EVALUATION_COUNTERS},
        }
        if measured_comparisons:
            evaluation["measured_compute"] = {
                "comparisons": measured_comparisons, "all_comparisons_measured": measured_comparisons == comparisons,
                "by_arm": compute,
                "total": {counter: sum(counts[counter] for counts in compute.values())
                          for counter in EVALUATION_TIME_COUNTERS},
            }
    return {"terminal_attempts": len(observations), "training": training, "evaluation": evaluation}


def _replay_proofs(host, compare, trust, now, max_age):
    proofs = {}
    for attempt, (audit, protocol) in compare.items():
        draw = audit["freeze"].get("panel_draw")
        sampled = draw is not None and draw["sample_blocks"] != draw["population_blocks"]
        require(not sampled or "frame_proof" in protocol, "RSI_TRANSFER_SAMPLED_FRAME_PROOF_REQUIRED")
        required = {name for name in ("frame_proof", "forward_proof") if name in protocol}
        require(not required or host.native_backend is not None, "RSI_TRANSFER_PROOF_ENVIRONMENT_REQUIRED")
        checked = {}
        if "frame_proof" in required:
            frame = host.updates.gate.certify_frame(audit["freeze"]["protocol"], installation=host.native_backend,
                                                   trust=trust, now=now, max_age=max_age)
            require(frame["matches_recorded_certificate"] is True, "RSI_TRANSFER_PROOF_BINDING")
            checked["frame"] = _digest(frame["certificate"])
        if "forward_proof" in required:
            evaluator, materials = _restore(audit["signed_report"])
            reviewer, extra = _restore(audit["signed_review"])
            result = forward_proof.check_signed(host.updates.gate, audit, audit["report_bytes"], evaluator, reviewer,
                                                materials | extra, action=audit["decision"]["review_action"], trust=trust, now=now, age=None,
                                                installation=host.native_backend)
            checked["forward"] = _digest(result)
        proofs[attempt] = checked
    return proofs


def review_transfer(host, subject, history, assessments, head, direction, *, trust, witness_trust, now, max_age):
    """Recompute scoped transfer, preserving negative results and their reason."""
    from .shared_identity import validator_identity

    by_attempt = {row["attempt"]: row for row in assessments}
    reviews = [(entry, by_attempt[entry["attempt"]]["assessment"]) for entry in history["attempts"]]
    summary = scientific_transfer.summarize_verified_transfer(history, reviews)
    decisions = summary.get("scientific_decisions", {})
    decision_gain = (decisions.get("repeated_gain_under_both_decision_harnesses") is True
        or decisions.get("repeated_gain_on_sampled_finite_frames_under_both_harnesses") is True
    )
    comparable = decision_gain or (summary["repeated_improvement_on_declared_cells"]
                                    and summary["positive_weight_gain_under_both_harnesses_on_every_update"])
    finished = [entry for entry in history["attempts"] if entry["status"] != "pending"]
    completed = [entry for entry in finished if entry["status"] == "completed"]
    compare = {}
    blockers = []
    if not comparable or len(completed) < 2:
        blockers.append("RSI_TRANSFER_REPEATED_PROTECTED_GAIN_REQUIRED")
    if head is None or head["checkpoint"] != subject["checkpoint"] or head["usable"] is not True:
        blockers.append("RSI_TRANSFER_CURRENT_SELECTION_REQUIRED")
    if decision_gain:
        owner_adopted = decisions.get("each_completed_update_has_source_bound_evaluation") is True
    else:
        owner_adopted = all((entry["scientific_protocol"] or {}).get("owner_attested_measured_study_adopted") is True
                            for entry in completed)
    if not owner_adopted:
        blockers.append("RSI_TRANSFER_MEASURED_OWNER_STUDY_REQUIRED")
    if not all(entry["attempt"] in direction.get("authorizations", {}) for entry in completed):
        blockers.append("RSI_TRANSFER_SIGNED_DIRECTION_REQUIRED")
    for entry in completed:
        stage = by_attempt[entry["attempt"]]
        if stage["recorded_decision"] is None:
            blockers.append("RSI_TRANSFER_INDEPENDENT_PROMOTION_REQUIRED")
            continue
        checked = stage["assessment"]
        audit = host.updates.gate.audit(checked["protocol"])
        compare[entry["attempt"]] = (audit, decode(audit["protocol_bytes"]))
        if stage["recorded_decision"]["status"] != "PROMOTED" or not checked["protected_confirmation_checked"]:
            blockers.append("RSI_TRANSFER_INDEPENDENT_PROMOTION_REQUIRED")
    observations = {}
    try:
        observations = _observe(host, subject, finished, direction, witness_trust, now, compare)
    except VerificationError as error:
        blockers.append(error.code)
    else:
        if any("evaluation_compute" not in observations[attempt] for attempt in compare):
            blockers.append("RSI_TRANSFER_EVALUATION_COMPUTE_REQUIRED")
    proofs = {}
    if not blockers:
        try:
            proofs = _replay_proofs(host, compare, trust, now, max_age)
        except VerificationError as error:
            blockers.append(error.code)
    return {
        "format": RESULT_FORMAT, "candidate": subject["candidate"], "subject_sha256": host.adopted_digest,
        "validator": validator_identity(review_transfer),
        "host_approval_sha256": host.host_approval_sha256, "checkpoint": subject["checkpoint"],
        "evaluated_at": now, "trust_snapshot": witness_trust.identity(), "status": "ESTABLISHED" if not blockers else "NOT_ESTABLISHED",
        "scoped_repeated_gain": comparable, "campaign_transfer": summary, "observations": observations,
        "observed_resource_totals": _resource_totals(observations),
        "native_proofs": proofs, "blockers": sorted(set(blockers)), "production_authorized": False,
    }
