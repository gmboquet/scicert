"""Candidate-bound RSI stage replay for project acceptance.

The host chooses the release, current trust, campaign database, evaluation
subject and original evidence. A terminal trainer receipt is an origin
attestation. It does not establish independent observation of human-directed
work. No supported stage currently proves the full W55-RSI01 obligation.
"""
from dataclasses import dataclass, field, replace

from scicert import _INITIAL_SCIENTIFIC_BUILD
from scicert.campaign.trainer_updates import TrainerUpdates
from scicert.core.codec import canonical, decode, raw_digest
from scicert.core.errors import VerificationError, require
from scicert.core.identity import build_identity, registry_identity
from scicert.core.lean_bridge import LeanInstallation
from scicert.numerics.rational import format_q, rational
from scicert.policy.evaluator_review import verify_evaluator_review
from scicert.policy.observed_training import symbol_scale
from scicert.policy.training_admission import AdmissionInputs, TrainingAdmission
from scicert.policy.trust_snapshot import TrustSnapshot

from .attestations import verify_attestation
from .producer_conformance import CHECKPOINT_FORMAT, FORMAT as CONFORMANCE_FORMAT, assess_checkpoint
from .producer_conformance import assess as assess_conformance
from .rsi_directed_execution import review_observed_directed_execution
from .rsi_promotion import PromotionRehearsal, review_promotions
from .rsi_transfer import ExecutionObservations, review_transfer
from .workload_measurement import HostJob, RetainedHostJob, validate_workload_report


@dataclass(frozen=True)
class EvaluatorReview:
    """Host-provided signed decisions on one exact fit record and reviewer protocol."""
    record: bytes
    protocol: bytes
    covariance_source: bytes
    signatures: dict
    attachments: dict
    trust: TrustSnapshot


@dataclass(frozen=True)
class Workload:
    """A host-retained timing record with independent job/environment bindings."""
    protocol: bytes
    report: bytes
    jobs: dict


def _require_general_execution(execution):
    # A null slot in an ordinary manifest carries no provider material.
    require(execution is None, "UNSUPPORTED_RSI_CONFORMANCE_PROFILE",
            "Producer execution custody requires a separate application installation.")


def _conformance_request(raw):
    """Admit the two general formats before acquiring any conformance attachments."""
    request = decode(raw)
    require(type(request) is dict and request.get("format") in (CONFORMANCE_FORMAT, CHECKPOINT_FORMAT)
            and "pilot_execution" not in request, "UNSUPPORTED_RSI_CONFORMANCE_PROFILE",
            "This installation reviews ordinary source and checkpoint conformance only.")
    return request


@dataclass(frozen=True)
class Conformance:
    """Original signed criteria and source or observation bytes for the selected model."""
    request: bytes
    attestations: dict
    attachments: dict
    reviewer: str
    trust: TrustSnapshot
    pilot_execution: None = None

    def __post_init__(self):
        _require_general_execution(self.pilot_execution)


@dataclass(frozen=True)
class TrainingDirection:
    """Host-selected accountable director and original signed directions by attempt.

    The signature authenticates the instruction and its declared issue time.
    The host must establish the identity of the human who controls the key.
    """
    director: str
    signatures: dict
    attachments: dict
    trust: TrustSnapshot


@dataclass(frozen=True)
class RSIStageInputs:
    """Host configuration, never loaded from the submitted acceptance document.

    selection is an independently pinned scicert-rsi-acceptance-subject/1 JSON
    document. Its stage pins may be null when the corresponding inputs are absent.
    records supplies AdmissionInputs by the original training row's record_id.
    checkpoints supplies every original checkpoint in the selected campaign.
    """
    selection: bytes
    adopted_digest: str
    updates: TrainerUpdates
    checkpoints: dict
    records: dict
    ablations: dict = field(default_factory=dict)
    review: EvaluatorReview | None = None
    workload: Workload | None = None
    conformance: Conformance | None = None
    direction: TrainingDirection | None = None
    host_approval_sha256: str | None = None
    campaign_trust: TrustSnapshot | None = None
    execution_observations: ExecutionObservations | None = None
    native_backend: LeanInstallation | None = None
    promotion_rehearsal: PromotionRehearsal | None = None


def _hash(value):
    return raw_digest(canonical(value))


def _selection(host, candidate, withdrawn):
    require(type(host.selection) is bytes and raw_digest(host.selection) == host.adopted_digest,
            "RSI_ACCEPTANCE_SUBJECT_PIN")
    subject = decode(host.selection)
    keys = {"format", "candidate", "campaign", "generation", "checkpoint", "training_environment",
            "proof_environment", "review_protocol", "performance_protocol", "performance_report", "conformance_request"}
    require(type(subject) is dict and set(subject) == keys and subject["format"] == "scicert-rsi-acceptance-subject/1",
            "RSI_ACCEPTANCE_SUBJECT")
    checker = build_identity()
    require(candidate == subject["candidate"] == {"source_digest": checker, "build_digest": checker,
            "registry_digest": registry_identity()} and checker == _INITIAL_SCIENTIFIC_BUILD, "RSI_ACCEPTANCE_CANDIDATE")
    for key in keys - {"format", "candidate", "campaign"}:
        token = subject[key]
        if key in {"review_protocol", "performance_protocol", "performance_report", "conformance_request"} and token is None:
            continue
        require(type(token) is str and len(token) == 71 and token.startswith("sha256:")
                and all(c in "0123456789abcdef" for c in token[7:]), "RSI_ACCEPTANCE_SUBJECT")
    require(not (set(candidate.values()) | {host.adopted_digest, host.host_approval_sha256} |
            {v for v in subject.values() if type(v) is str}).intersection(withdrawn), "RSI_ACCEPTANCE_WITHDRAWN")
    require((subject["performance_protocol"] is None) == (subject["performance_report"] is None),
            "RSI_ACCEPTANCE_PERFORMANCE_PINS")
    return subject


def _current(trust, unavailable, now, max_age):
    require(type(trust) is TrustSnapshot and trust.fresh(now, max_age), "RSI_ACCEPTANCE_STALE_TRUST")
    # Some underlying historical replay APIs accept only a withdrawal set.
    return TrustSnapshot(trust.as_of, trust.expires_at, trust.issuers,
                         trust.withdrawn | trust.advisories | unavailable, trust.advisories)


def direction_statement(*, candidate, campaign, generation, attempt):
    """Content to authorize before the host reserves the named trainer request."""
    return {"format": "scicert-rsi-training-direction/1", "action": "AUTHORIZE_TRAINING_ATTEMPT",
            "candidate": candidate, "campaign": campaign, "generation": generation, "attempt": attempt}


def _directions(host, subject, history, trust, now, max_age):
    v = host.direction
    require(type(v) is TrainingDirection and type(v.signatures) is dict and type(v.attachments) is dict,
            "SIGNED_TRAINING_DIRECTION_REQUIRED")
    current = _current(v.trust, trust.withdrawn, now, max_age)
    require(v.director in current.issuers and v.director not in current.withdrawn
            and current.issuers[v.director]["valid_from"] <= now <= current.issuers[v.director]["valid_until"],
            "RSI_ACCEPTANCE_DIRECTION_AUTHORITY")
    attempts = {a["attempt"]: a for a in history["attempts"]}
    require(set(v.signatures) <= set(attempts), "RSI_ACCEPTANCE_DIRECTION_SUBJECT")
    result = {}
    for key, envelope in v.signatures.items():
        d = decode(host.updates.evidence(key)["request"])
        require(type(envelope) is dict and envelope.get("signer_id") == v.director and d["trainer"] in trust.issuers and
                _hash(envelope) not in current.withdrawn and key not in current.withdrawn and
                trust.issuers[d["trainer"]]["public_key"] != current.issuers[v.director]["public_key"],
                "RSI_ACCEPTANCE_DIRECTION_AUTHORITY")
        body = verify_attestation(envelope, v.attachments, current.issuers, subject=key, purpose="protocol-commitment",
                                  evaluation_time=now, withdrawn=current.withdrawn)
        require(body == direction_statement(candidate=subject["candidate"], campaign=subject["campaign"],
                                            generation=subject["generation"], attempt=key), "RSI_ACCEPTANCE_DIRECTION_SUBJECT")
        require(envelope["issued_at"] <= attempts[key]["opened_at"], "RSI_ACCEPTANCE_DIRECTION_CHRONOLOGY")
        result[key] = {"director": v.director, "attestation": _hash(envelope), "signed_at": envelope["issued_at"],
                       "reservation": attempts[key]["opened_at"]}
    return {"authorizations": result, "trust": current.identity(),
            "directed_completed_updates": sum(key in result and a["status"] == "completed" for key, a in attempts.items()),
            "independent_witness_of_execution": False, "human_identity_independently_verified": False}


def _material(host, key, *, withdrawn, now, max_age):
    original = host.records.get(key)
    require(type(original) is AdmissionInputs and original.custody is not None, "RSI_ACCEPTANCE_ADMISSION_REQUIRED")
    custody = original.custody
    age = min(max_age, custody.max_age)
    trust = _current(custody.trust, withdrawn, now, age)
    return replace(original, custody=replace(custody, trust=trust, now=now, max_age=age))


def _datasets(host, subject, dataset_ids, withdrawn, now, max_age, *, advisories=frozenset()):
    def resolve(key):
        return _material(host, key, withdrawn=withdrawn, now=now, max_age=max_age)

    unavailable = withdrawn | advisories
    datasets = {}
    members = {}
    for key in dataset_ids:
        checked = host.updates.store.read_dataset(key, admission=TrainingAdmission(resolve), withdrawn=unavailable)
        records = []
        for row in checked["rows"]:
            admission = row["admission"]
            lock = admission["generation_lock"]
            require(lock["generation_id"] == subject["generation"] and
                    lock["dependencies"]["proof_environment"] == subject["proof_environment"] and
                    lock["dependencies"]["checker"] == subject["candidate"]["build_digest"] and
                    lock["dependencies"]["registry"] == subject["candidate"]["registry_digest"],
                    "RSI_ACCEPTANCE_GENERATION_BINDING")
            record = row["record"]
            require(not {record["record_digest"], admission["admission_digest"]}.intersection(unavailable),
                    "RSI_ACCEPTANCE_WITHDRAWN")
            members[record["record_digest"]] = canonical(record)
            records.append({"record": record["record_digest"], "record_bytes": raw_digest(members[record["record_digest"]]),
                            "request": admission["dependencies"]["request"], "contract": admission["dependencies"]["contract"],
                            "admission": admission["admission_digest"], "scope": admission["decision_scope"],
                            "kernel_scope": admission["kernel_scope"], "task": decode(resolve(record["record_id"]).contract)["task_id"]})
        datasets[key] = records
    return datasets, members


def _review(host, subject, members, unavailable, now, max_age):
    v = host.review
    require(type(v) is EvaluatorReview and raw_digest(v.protocol) == subject["review_protocol"],
            "RSI_ACCEPTANCE_REVIEW_REQUIRED")
    row = decode(v.record)
    require(type(row) is dict and type(row.get("record_digest")) is str and members.get(row["record_digest"]) == v.record,
            "RSI_ACCEPTANCE_REVIEW_OUTSIDE_DATASET")
    material = _material(host, row["record_id"], withdrawn=unavailable, now=now, max_age=max_age)
    review_trust = _current(v.trust, unavailable, now, max_age)
    result = verify_evaluator_review(v.record, material, signatures=v.signatures, attachments=v.attachments,
                                    protocol=v.protocol, adopted_digest=subject["review_protocol"],
                                    covariance_source=v.covariance_source, review_trust=review_trust,
                                    now=now, max_age=max_age)
    require(result["controls"]["generation_id"] == subject["generation"], "RSI_ACCEPTANCE_REVIEW_GENERATION")
    return result


def _workload(host, subject, tasks):
    v = host.workload
    require(type(v) is Workload and type(v.report) is bytes and raw_digest(v.report) == subject["performance_report"],
            "RSI_ACCEPTANCE_PERFORMANCE_REQUIRED")
    evidence = validate_workload_report(v.protocol, adopted_digest=subject["performance_protocol"], report=v.report)
    plan = decode(v.protocol)
    require(plan["task"] in tasks and type(v.jobs) is dict, "RSI_ACCEPTANCE_PERFORMANCE_TASK")
    # This narrow profile can bind a workload consuming raw checkpoint bytes.
    # A generic cached report for an unrelated task or model is insufficient.
    for row in plan["cases"]:
        require(row["input"] == subject["checkpoint"], "RSI_ACCEPTANCE_PERFORMANCE_MODEL")
        job = v.jobs.get(row["job"])
        require(type(job) in (HostJob, RetainedHostJob) and job.identity() == row["implementation"]
                and job.environment_digest == subject["training_environment"], "RSI_ACCEPTANCE_PERFORMANCE_JOB")
    return {"report": subject["performance_report"], "protocol": subject["performance_protocol"],
            "summary": evidence["summary"], "scope": evidence["scope"], "timing_independently_observed": False}


def _bind_pilot_measurements(evidence, governing):
    """Attribute signed conformance to the exact protected rows and adopted error criterion."""
    scope = governing["producer_conformance_scope"]
    criteria = governing["criteria"]
    require(evidence["observable"] == scope["observable"] and evidence["unit"] == criteria["unit"],
            "RSI_CONFORMANCE_ADOPTED_OBSERVABLE")
    ancestry = evidence["source_ancestry"]["reference"]
    coordinates = {row["case"]: row for row in governing["measured_study"].get("promotion_measurements", ())}
    roster = {row["case_id"]: row for row in governing["promotion_roster"]}
    criterion_unit = governing["measured_study"]["criterion_unit"]
    dimension, criterion_scale = symbol_scale(criterion_unit, difference=True)
    require(list(dimension) == criteria["unit"], "RSI_CONFORMANCE_ADOPTED_UNITS")
    cases = []
    for row in evidence["cases"]:
        identifier = row["case"]
        coord, reserved = coordinates.get(identifier), roster.get(identifier)
        require(coord is not None and reserved is not None, "RSI_CONFORMANCE_ADOPTED_HOLDOUT")
        observed = row["evidence"]
        measured = observed["measurement_source"]
        pin_set = {observed["conditions"], measured, observed["operator"], observed["calibration"]}
        if observed["calibration_source"] is not None:
            pin_set.add(observed["calibration_source"])
        require(measured == coord["observation"] == reserved["source"] and
                reserved["family"] in ancestry["source_family"] and
                pin_set <= set(reserved["members"]), "RSI_CONFORMANCE_ADOPTED_HOLDOUT")
        loc = observed["row"]
        require(coord["locator"] == {"column": loc["row_key_column"], "value": loc["row_key"],
                                    "measurement_column": loc["column"]}, "RSI_CONFORMANCE_ADOPTED_HOLDOUT")
        observed_dimension, observed_scale = symbol_scale(coord["observation_unit"])
        require(observed_dimension == dimension, "RSI_CONFORMANCE_ADOPTED_UNITS")
        error = rational(row["absolute_error"]) * observed_scale / criterion_scale
        require(error <= rational(criteria["threshold"]), "RSI_CONFORMANCE_ADOPTED_THRESHOLD")
        cases.append({"case": identifier, "family": reserved["family"],
                      "measurement_source": measured, "absolute_error": format_q(error)})
    return {"status": "MATCHED_ADOPTED_MEASUREMENT_SCOPE", "scientific_protocol": governing["scientific_protocol"],
            "criteria_sha256": governing["criteria_digest"], "observation_model_sha256": scope["observation_model_sha256"],
            "target": governing["target"], "error_unit": criterion_unit, "cases": cases}


def _pilot_context(subject, history, assessments):
    attempts = history["attempts"]
    selected = [row for row in attempts if row["status"] == "completed" and row["post"] == subject["checkpoint"]]
    require(history["ancestry_current"] and len(selected) == 1, "RSI_CONFORMANCE_CAMPAIGN_LINEAGE")
    attempt = selected[0]
    governing = attempt["scientific_protocol"] or {}
    require(governing.get("owner_attested_measured_study_adopted") is True and
            "producer_conformance_scope" in governing and
            (governing["campaign"], governing["generation"]) == (subject["campaign"], subject["generation"]),
            "RSI_CONFORMANCE_ADOPTED_MEASURED_PILOT")
    checked = next((row["assessment"] for row in assessments if row["attempt"] == attempt["attempt"]), None)
    require(checked and checked["protected_confirmation_checked"] and checked["prospective_promotion_roster_matched"],
            "RSI_CONFORMANCE_ADOPTED_HOLDOUT")
    return attempt, governing, checked


def _require_disjoint_training(evidence, subject, history, store):
    reference_roots = set().union(*evidence["source_ancestry"]["reference"].values())
    fit_roots = {pin for item in history["attempts"] if item["status"] == "completed"
                 for pin in (item["scientific_protocol"] or {}).get("producer_conformance_scope", {}).get("fit_roots", ())}
    require(reference_roots.isdisjoint(fit_roots) and
            store.current_training_use("checkpoint", subject["checkpoint"], withdrawn=reference_roots)["usable"],
            "RSI_CONFORMANCE_FIT_ANCESTRY")


def _pilot_comparison(evidence, subject, history, assessments, store):
    require(evidence["measured_agreement_on_requested_cases"], "RSI_CONFORMANCE_MEASURED_AGREEMENT_REQUIRED")
    attempt, governing, _ = _pilot_context(subject, history, assessments)
    _require_disjoint_training(evidence, subject, history, store)
    return {"attempt": attempt["attempt"], **_bind_pilot_measurements(evidence, governing)}


def _checkpoint_conformance(host, subject, history, assessments, campaign_trust, trust, now, max_age):
    attempt, governing, checked = _pilot_context(subject, history, assessments)
    originals = checked["promotion_originals"]
    trainer = campaign_trust.issuers.get(originals["trainer"])
    require(trainer is not None, "CONFORMANCE_CHECKPOINT_AUTHORITY")
    scope = {
        "checkpoint_sha256": subject["checkpoint"],
        "scientific_protocol_sha256": governing["scientific_protocol"],
        "comparison_protocol_sha256": originals["protocol_sha256"],
        "comparison_report_sha256": originals["report_sha256"],
    }
    v = host.conformance
    evidence = assess_checkpoint(v.request, scope=scope, governing=governing, assessment=checked,
                                 trainer_key=trainer["public_key"], attachments=v.attachments,
                                 attestations=v.attestations, reviewer=v.reviewer, trust=trust, now=now, max_age=max_age)
    try:
        require(evidence["measured_agreement_on_requested_cases"], "RSI_CONFORMANCE_MEASURED_AGREEMENT_REQUIRED")
        _require_disjoint_training(evidence, subject, history, host.updates.store)
    except VerificationError as error:
        binding = {"status": "NOT_ESTABLISHED", "diagnostic": error.code}
    else:
        binding = {"status": "MATCHED_ADOPTED_MEASUREMENT_SCOPE", "attempt": attempt["attempt"],
                   "target": governing["target"], "criteria_sha256": governing["criteria_digest"],
                   "observation_model_sha256": governing["producer_conformance_scope"]["observation_model_sha256"],
                   **scope}
    return {**evidence, "adopted_pilot_comparison": binding}


def _conformance(host, subject, history, assessments, campaign_trust, withdrawn, now, max_age):
    v = host.conformance
    require(type(v) is Conformance and type(v.request) is bytes and raw_digest(v.request) == subject["conformance_request"],
            "RSI_ACCEPTANCE_CONFORMANCE_REQUIRED")
    current = _current(v.trust, withdrawn, now, max_age)
    _require_general_execution(v.pilot_execution)
    request = _conformance_request(v.request)
    if request["format"] == CHECKPOINT_FORMAT:
        return _checkpoint_conformance(host, subject, history, assessments, campaign_trust, current, now, max_age)
    evidence = assess_conformance(v.request, attachments=v.attachments, attestations=v.attestations,
                                  reviewer=v.reviewer, trust=current, now=now, max_age=max_age)
    require(all(row["evidence"]["candidate_source"] == subject["checkpoint"] for row in evidence["cases"]),
            "RSI_ACCEPTANCE_CONFORMANCE_MODEL")
    try:
        binding = _pilot_comparison(evidence, subject, history, assessments, host.updates.store)
    except VerificationError as error:
        binding = {"status": "NOT_ESTABLISHED", "diagnostic": error.code}
    return {**evidence, "adopted_pilot_comparison": binding}


def _campaign(host, subject, trust, now, max_age, blockers):
    options = dict(checkpoints=dict(host.checkpoints), trust=trust, now=now, max_age=max_age)
    updates = host.updates
    history, reviews = updates.release_review(subject["campaign"], ablations=host.ablations, **options)
    completed = [a for a in history["attempts"] if a["status"] == "completed"]
    latest = completed[-1]["post"] if completed else history["attempts"][0]["pre"]
    require(latest == subject["checkpoint"], "RSI_ACCEPTANCE_CHECKPOINT")
    decisions = updates.gate.decisions(subject["campaign"])
    head = updates.gate.current(subject["campaign"], trust=trust, now=now, max_age=max_age) if decisions else None
    by_protocol = {d["protocol"]: d for d in decisions}
    seen = set()
    stages = []
    for attempt, (draft, assessment, unavailable) in zip(history["attempts"], reviews, strict=True):
        key = attempt["attempt"]
        require(draft["environment"] == subject["training_environment"], "RSI_ACCEPTANCE_TRAINER_ENVIRONMENT")
        governing = attempt["scientific_protocol"]
        if governing is None:
            blockers.add("OWNER_ADOPTED_PROTOCOL_REQUIRED")
        else:
            require(governing["generation"] == subject["generation"], "RSI_ACCEPTANCE_PROTOCOL_GENERATION")
            if not governing["owner_attested_measured_study_adopted"]:
                blockers.add("MEASURED_STUDY_OWNER_ADOPTION_REQUIRED")
        if unavailable is not None:
            blockers.add(unavailable)
            stages.append({"attempt": key, "environment": draft["environment"], "trainer": draft["trainer_artifact"],
                           "assessment": None, "recorded_decision": None, "current_replay_diagnostic": unavailable})
            continue
        terminal = by_protocol.get(assessment["protocol"])
        if terminal is not None:
            require(terminal["baseline"] == attempt["pre"] and terminal["candidate"] == attempt["post"] and
                    terminal["status"] == assessment["promotion_status"] and
                    (terminal["status"] == "REJECTED" or
                     terminal["review_action"] == "APPROVE" and all(terminal["checks"].values()) and not terminal["reasons"]),
                    "RSI_ACCEPTANCE_PROMOTION_DECISION")
            seen.add(assessment["protocol"])
        elif attempt["status"] == "completed":
            blockers.add("TERMINAL_PROMOTION_REVIEW_REQUIRED")
        if attempt["status"] == "completed" and not assessment["protected_confirmation_checked"]:
            blockers.add("PROTECTED_CONFIRMATION_REQUIRED")
        if attempt["status"] == "completed" and not (
            assessment["ablation_bound_in_all_case_feedback"] or assessment.get("decision_harness_evidence_current") is True
        ):
            blockers.add("CUSTODY_BOUND_ABLATION_REQUIRED")
        stages.append({"attempt": key, "environment": draft["environment"], "trainer": draft["trainer_artifact"],
                       "assessment": assessment, "recorded_decision": terminal})
    # Keep unrelated gate decisions visible without describing them as assessed trainer updates.
    others = [d for d in decisions if d["protocol"] not in seen]
    if others:
        blockers.add("PROMOTION_DECISION_WITHOUT_MATCHING_UPDATE")
    if len(completed) < 2:
        blockers.add("TWO_LINKED_COMPLETED_UPDATES_REQUIRED")
    if not history["ancestry_current"]:
        blockers.add("TRAINING_ANCESTRY_NO_LONGER_CURRENT")
    return history, stages, others, decisions, head


def evaluate_rsi_stages(host: RSIStageInputs, *, candidate, trust, now, max_age):
    """Recompute the currently supported evidence; fail closed on mismatched identity.

    Separate stage rejections are returned with diagnostics. No candidate-supplied
    report, table of successes or callable validation callback is accepted.
    """
    require(type(host) is RSIStageInputs and type(host.updates) is TrainerUpdates and
            type(host.checkpoints) is dict and type(host.records) is dict and type(host.ablations) is dict,
            "RSI_ACCEPTANCE_HOST_INPUTS")
    require(type(trust) is TrustSnapshot and trust.fresh(now, max_age), "RSI_ACCEPTANCE_STALE_TRUST")
    sources = [trust] + [v.custody.trust for v in host.records.values() if type(v) is AdmissionInputs and v.custody]
    sources += [v.trust for v in (host.review, host.conformance, host.direction)
                if type(v) in (EvaluatorReview, Conformance, TrainingDirection)]
    campaign_trust = trust if host.campaign_trust is None else host.campaign_trust
    sources.append(campaign_trust)
    require(all(type(t) is TrustSnapshot for t in sources), "RSI_ACCEPTANCE_STALE_TRUST")
    if host.campaign_trust is not None:
        issuers = trust.issuers
        require(all(issuers.get(key) == record for key, record in campaign_trust.issuers.items()),
                "RSI_ACCEPTANCE_CAMPAIGN_ISSUERS")
    unavailable = frozenset().union(*(t.withdrawn | t.advisories for t in sources))
    current = _current(campaign_trust, unavailable, now, max_age)
    subject = _selection(host, candidate, unavailable)
    blockers = set()
    history, assessments, other_decisions, decisions, head = _campaign(host, subject, current, now, max_age, blockers)
    stages = {}
    def stage(name, operation):
        try:
            stages[name] = {"replayed": True, "evidence": operation()}
        except VerificationError as error:
            blockers.add(error.code)
            stages[name] = {"replayed": False, "diagnostic": error.code}

    try:
        dataset_ids = sorted({ds for attempt in history["attempts"] for ds in attempt["datasets"]})
        datasets, members = _datasets(host, subject, dataset_ids, unavailable, now, max_age)
    except VerificationError as error:
        blockers.add(error.code)
        datasets, members = {}, {}
    for attempt in history["attempts"]:
        governing = attempt["scientific_protocol"]
        if governing is not None and datasets:
            rows = [r for key in attempt["datasets"] for r in datasets[key]]
            if not any(governing["request_digest"] in r["request"] and governing["reward_contract_digest"] in r["contract"]
                       for r in rows):
                blockers.add("RSI_ACCEPTANCE_PROTOCOL_TASK")
    stage("evaluator_review", lambda: _review(host, subject, members, unavailable, now, max_age))
    review = stages["evaluator_review"].get("evidence")
    if review and not review["both_reviewers_accept_scoped_boundary"]:
        blockers.add("EVALUATOR_BOUNDARY_CHANGES_REQUIRED")
    stage("workload", lambda: _workload(host, subject, {r["task"] for rows in datasets.values() for r in rows}))
    stage("conformance", lambda: _conformance(host, subject, history, assessments, current, unavailable, now, max_age))
    stage("training_direction", lambda: _directions(host, subject, history, current, now, max_age))
    direction = stages["training_direction"].get("evidence")
    if not direction or direction["directed_completed_updates"] < 2:
        blockers.add("TWO_DIRECTED_UPDATE_RECEIPTS_REQUIRED")
    workload = stages["workload"].get("evidence")
    if workload and not workload["summary"]["all_targets_met"]:
        blockers.add("WORKLOAD_TARGETS_NOT_MET")
    conformance = stages["conformance"].get("evidence")
    if conformance:
        if conformance["status"] != "AGREES":
            blockers.add("PRODUCER_CONFORMANCE_" + conformance["status"])
        comparison = conformance["adopted_pilot_comparison"]
        if comparison["status"] == "NOT_ESTABLISHED":
            blockers.add(comparison["diagnostic"])
    if workload and set(workload["summary"]["groups"]["role"]) != {"producer", "verifier"}:
        blockers.add("REPRESENTATIVE_PRODUCER_AND_VERIFIER_WORKLOAD_REQUIRED")
    witness_trust = _current(trust, unavailable, now, max_age)
    protected_transfer = review_transfer(host, subject, history, assessments, head, direction or {},
                                         trust=current, witness_trust=witness_trust,
                                         now=now, max_age=max_age)
    promotion_review = review_promotions(host, subject, history, assessments, head, decisions, other_decisions,
                                         protected_transfer, trust=current, witness_trust=witness_trust,
                                         now=now, max_age=max_age)
    # Each public checker has its own transaction. Detect a changed campaign or
    # promotion outcome across the replay, including a concurrent late decision.
    require(history == host.updates.audit(subject["campaign"], checkpoints=host.checkpoints, trust=current,
                                           now=now, max_age=max_age) and
            host.updates.gate.decisions(subject["campaign"]) == decisions and
            (head is None or head == host.updates.gate.current(subject["campaign"], trust=current, now=now, max_age=max_age)),
            "RSI_ACCEPTANCE_CAMPAIGN_CHANGED")
    external_requirements = ["INDEPENDENT_HUMAN_DIRECTED_EXECUTION_UNVERIFIED", "SCIENTIFIC_EMPIRICAL_QUALIFICATION_REQUIRED",
                             "APPLICABLE_NATIVE_PROOF_REQUIRED", "INDEPENDENT_PILOT_TRANSFER_REQUIRED"]
    body = {"format": "scicert-rsi-stage-replay/1", "subject": subject, "subject_digest": host.adopted_digest,
            "candidate": candidate, "evaluated_at": now, "trust_snapshot": current.identity(),
            "history": history, "promotion_head": head, "assessments": assessments, "other_recorded_decisions": other_decisions,
            "datasets": datasets, "stages": stages, "protected_transfer": protected_transfer,
            "promotion_review": promotion_review, "blockers": sorted(blockers),
            "external_qualification_outside_this_replay": external_requirements,
            "supported_stage_checks_satisfied": not blockers,
            "w55_rsi01_established": False, "scientific_improvement_established": False,
            "production_authorized": False}
    if host.execution_observations is not None:
        observed = review_observed_directed_execution(
            history, assessments, direction or {}, protected_transfer, promotion_review,
        )
        body["observed_directed_execution"] = observed
        if observed["human_identity_independently_verified"]:
            external_requirements.remove("INDEPENDENT_HUMAN_DIRECTED_EXECUTION_UNVERIFIED")
    if host.host_approval_sha256 is not None:
        body["host_approval_sha256"] = host.host_approval_sha256
        body["project_trust_snapshot"] = trust.identity()
    return {**body, "report_digest": _hash(body)}

