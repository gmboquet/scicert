"""Audit externally run weight updates and their separate scoped evaluation.

The host reserves each attempt before execution. The trainer signs its terminal
outcome and resource counters. Checkpoint bytes and registered ancestry can be
checked independently. These checks cannot prove that weights changed because
the reported algorithm ran, or that undisclosed jobs or data do not exist.
"""
from fractions import Fraction
import re

from ..core.budget import Limits
from ..core.codec import canonical, decode, raw_digest
from ..core.errors import VerificationError, require
from ..evidence.attestations import verify_attestation
from ..numerics.rational import format_q, rational
from ..policy.training_import import SQLiteTrainingStore
from ..policy.trust_snapshot import TrustSnapshot
from .sealed_observations import check_decision_public
from .promotion import CheckpointPromotionGate, _protocol, _restore, _roles, _scores, _signed, _unpack_observed, identity
from . import forward_proof, frame_proof, decision_campaign, decision_dataset, decision_fit, decision_study, calibrated_fit, fit_update_lineage, interval_step, linear_fit, measured_fit, owner_criterion, promotion_panel, promotion_risk, relu_fit, routed_forecast, routed_interval_fit, routed_selection


ATTEMPT = "scicert-external-trainer-attempt/1"
RECEIPT = "scicert-external-trainer-receipt/1"
TRACE = "scicert-external-trainer-counters/1"
ABLATION = "scicert-checkpoint-harness-ablation/1"
LIMITS = Limits(bytes=2_000_000, depth=20, nodes=150_000, string_chars=2048)
SHA = re.compile(r"sha256:[0-9a-f]{64}\Z", re.ASCII)
NAME = re.compile(r"[A-Za-z0-9][A-Za-z0-9_./:-]{0,127}\Z", re.ASCII)
COUNTERS = ("optimizer_steps", "examples_seen", "wall_ms", "cpu_ms", "accelerator_ms")
ARM_FIELDS = ("baseline_reference", "candidate_reference", "baseline_alternate", "candidate_alternate")


def _fields(obj, keys, code):
    require(type(obj) is dict and set(obj) == set(keys), code)


def _digest(value):
    require(type(value) is str and SHA.fullmatch(value), "TRAINER_DIGEST")


def _name(value):
    require(type(value) is str and NAME.fullmatch(value), "TRAINER_NAME")


def _blob(raw, *, limit=None):
    require(type(raw) is bytes and raw and (limit is None or len(raw) <= limit), "TRAINER_ARTIFACT_BYTES")
    return raw_digest(raw)


def _read(raw, fields):
    doc = decode(raw, LIMITS)
    _fields(doc, fields, "TRAINER_DOCUMENT_FIELDS")
    return doc


def _fresh(trust, now, max_age):
    require(type(trust) is TrustSnapshot and trust.fresh(now, max_age), "TRAINER_STALE_TRUST")


def _trace(raw, attempt, completed):
    doc = _read(raw, ("format", "attempt", "segments"))
    require(doc["format"] == TRACE and doc["attempt"] == attempt, "TRAINER_TRACE_BINDING")
    segments = doc["segments"]
    require(type(segments) is list and 1 <= len(segments) <= 4096, "TRAINER_TRACE_SEGMENTS")
    totals = dict.fromkeys(COUNTERS, 0)
    for segment in segments:
        _fields(segment, COUNTERS, "TRAINER_COUNTER_FIELDS")
        for key in COUNTERS:
            value = segment[key]
            require(type(value) is int and 0 <= value <= 2**48, "TRAINER_COUNTER")
            totals[key] += value
    if completed:
        require(all(totals[k] > 0 for k in ("wall_ms", "optimizer_steps", "examples_seen"))
                and totals["cpu_ms"] + totals["accelerator_ms"] > 0, "TRAINER_NO_UPDATE_WORK")
    return totals


def _terminal(raw, trace, attempt):
    d = _read(raw, ("format", "attempt", "status", "pre", "post", "trace", "totals", "reason"))
    require(d["format"] == RECEIPT and d["attempt"] == attempt and d["trace"] == raw_digest(trace), "TRAINER_RECEIPT_BINDING")
    require(d["status"] in ("completed", "aborted", "failed"), "TRAINER_STATUS")
    completed = d["status"] == "completed"
    if completed:
        _digest(d["post"])
        require(d["post"] != d["pre"] and d["reason"] is None, "TRAINER_UNCHANGED_CHECKPOINT")
    else:
        require(d["post"] is None and type(d["reason"]) is str and 0 < len(d["reason"].strip()) <= 512,
                "TRAINER_ADVERSE_OUTCOME")
    totals = _trace(trace, attempt, completed)
    require(canonical(d["totals"]) == canonical(totals), "TRAINER_COST_MISMATCH")
    return d


def _attest(raw, envelope, attachments, trainer, trust, now):
    require(type(envelope) is dict and envelope.get("signer_id") == trainer, "TRAINER_WRONG_SIGNER")
    # The attestation authenticates the exact submitted bytes, including serialization.
    subject = raw_digest(raw)
    body = verify_attestation(envelope, attachments, trust.issuers, subject=subject, purpose="origin",
                              evaluation_time=now, withdrawn=trust.withdrawn)
    require(body == {"format": "scicert-trainer-execution-origin/1", "receipt": subject}, "TRAINER_SIGNED_ACTION")
    require(identity(envelope) not in trust.withdrawn, "WITHDRAWN_ATTESTATION")
    return {k: attachments[envelope[k]["sha256"]] for k in ("payload", "signature")}


def _historically_unavailable(error, trust):
    return "WITHDRAW" in error.code or (error.code == "TRUST_SNAPSHOT_REBINDING" and bool(trust.withdrawn))


def _archivable_fit_failure(con, draft, error, trust):
    if draft.get("fit_replay") == decision_fit.PROFILE:
        return _historically_unavailable(error, trust)
    if draft.get("fit_replay") == interval_step.PROFILE:
        return (_historically_unavailable(error, trust) or "EXPIRED" in error.code or
                error.code in {"STALE_ATTESTATION", "ROUTED_TRAINING_CRITERION_UNSATISFIED"})
    return (_historically_unavailable(error, trust) and draft.get("scientific_protocol") is not None and
            owner_criterion.learning_study(con, draft["campaign"], draft["pre"]) == draft["scientific_protocol"])


def _draft(raw):
    d = decode(raw, LIMITS)
    require(type(d) is dict, "TRAINER_DOCUMENT_FIELDS")
    fields = {"format", "campaign", "generation", "attempt_id", "previous_update", "pre", "datasets", "trainer",
              "trainer_artifact", "config", "environment", "reference_harness", "alternate_harness"}
    if "scientific_protocol" in d:
        _digest(d["scientific_protocol"])
        fields.add("scientific_protocol")
    if "decision_study" in d:
        _digest(d["decision_study"])
        require(d.get("fit_replay") == decision_fit.PROFILE, "DECISION_STUDY_FIT_BINDING")
        fields.add("decision_study")
    if "fit_replay" in d:
        require((d["fit_replay"] == decision_fit.PROFILE and "scientific_protocol" not in d) or
                (d["fit_replay"] in (linear_fit.PROFILE, relu_fit.PROFILE, calibrated_fit.PROFILE, interval_step.PROFILE) and "scientific_protocol" in d), "TRAINER_FIT_REPLAY_PROFILE")
        fields.add("fit_replay")
    _fields(d, fields, "TRAINER_DOCUMENT_FIELDS")
    require(d["format"] == ATTEMPT and type(d["generation"]) is int and 1 <= d["generation"] <= 4096, "TRAINER_GENERATION")
    for k in ("campaign", "trainer", "attempt_id"):
        _name(d[k])
    for k in ("pre", "trainer_artifact", "config", "environment", "reference_harness", "alternate_harness"):
        _digest(d[k])
    if d["previous_update"] is not None:
        _digest(d["previous_update"])
    ds = d["datasets"]
    require(type(ds) is list and 1 <= len(ds) <= 64, "TRAINER_DATASETS")
    for i in ds:
        _digest(i)
    require(len(ds) == len(set(ds)) and d["reference_harness"] != d["alternate_harness"], "TRAINER_DISTINCT_INPUTS")
    return d


def _decision_history(con, audit, protocol, report, scores, checks, *, owner_binding=None, governing=None, custody=None):
    """Reconcile the authenticated inputs with the historical decision and head.

    A later withdrawal or rollback must not change a past review. The gate
    retains its original withdrawal facts, overlap check and selected revision.
    """
    p, decision, freeze = protocol, audit["decision"], audit["freeze"]
    allocation = promotion_risk.enrollment(con, p, stored=True)
    require(freeze.get("campaign_risk") == decision.get("campaign_risk") == allocation,
            "PROMOTION_CAMPAIGN_RISK_HISTORY")
    key = identity(p)
    evidence_id = identity({"report": raw_digest(audit["report_bytes"]), "evaluator": audit["signed_report"],
                            "review": audit["signed_review"]})
    require(decision["protocol"] == key and decision["report"] == identity(report) and decision["attempt"] == evidence_id
            and all(decision[k] == p[k] for k in ("campaign", "baseline", "candidate"))
            and canonical(decision["scores"]) == canonical(scores) and canonical(decision["checks"]) == canonical(checks),
            "TRAINER_GATE_METRICS")
    if "forward_proof" in p:
        require(forward_proof.authorities(scores["forward_certificates"]).issubset(decision["authority_dependencies"]),
                "TRAINER_GATE_METRICS")
    if "frame_proof" in p:
        require(frame_proof.authorities(scores["frame_certificate"]).issubset(decision["authority_dependencies"]),
                "TRAINER_GATE_METRICS")
    require(decision["review_action"] in ("APPROVE", "REJECT") and decision["status"] in ("PROMOTED", "REJECTED"),
            "TRAINER_GATE_DECISION")
    failed = [name for name, passed in checks.items() if not passed]
    scope = decision["evidence_scope"]
    if "draw_witness" in report:
        require(custody is not None and canonical(report["draw_witness"]) == canonical(scope.get("draw_witness")) ==
                canonical(custody.get("draw_witness")) and
                set(report["draw_witness"]["authority_dependencies"]).issubset(decision["authority_dependencies"]),
                "DRAW_WITNESS_BINDING")
    if any(scope.get("training_source_overlap", {}).values()):
        failed.append("protected case in checkpoint training lineage")
    promoted = decision["status"] == "PROMOTED"
    require(not promoted or (not failed and decision["review_action"] == "APPROVE"), "TRAINER_GATE_DECISION")
    at = decision["revision"]
    require(type(at) is int and at > 0 and type(freeze["revision"]) is int and freeze["revision"] > 0,
            "TRAINER_GATE_HISTORY")
    standing = con.execute("SELECT head,producer FROM promotion_history WHERE campaign=? AND revision=?",
                           (p["campaign"], at)).fetchone()
    require(standing and standing[0] == decision["head"], "TRAINER_GATE_HISTORY")
    if promoted:
        require(at == freeze["revision"] + 1 and standing == (p["candidate"], p["producer"]), "TRAINER_GATE_HISTORY")
    elif at != freeze["revision"] or standing[0] != p["baseline"]:
        failed.append("stale baseline revision")
    if any(decision[k] for k in ("baseline_withdrawals", "baseline_withdrawn_promotion_authorities", "candidate_withdrawals")):
        failed.append("checkpoint ineligible")
    if decision["review_action"] == "REJECT":
        failed.append("independent reviewer rejected")
    withdrawn = decision.get("withdrawn_promotion_authorities", [])
    require(type(withdrawn) is list and all(type(k) is str for k in withdrawn)
            and withdrawn == sorted(set(withdrawn)) and set(withdrawn) <= set(decision["authority_dependencies"]),
            "TRAINER_GATE_DECISION")
    if withdrawn:
        failed.append("promotion evidence withdrawn")
    legacy = False
    if owner_binding is not None:
        legacy = con.execute("SELECT r.rowid <= m.last_historical_result_rowid FROM promotion_results r "
                             "CROSS JOIN promotion_owner_accuracy_migration m WHERE r.id=?", (key,)).fetchone() == (1,)
    if owner_binding is not None and not legacy:
        from .owner_criterion import evaluate_owner_accuracy, roster_matches
        require(governing is not None and custody is not None and
                freeze.get("owner_accuracy_requirement", owner_binding) == decision.get("owner_accuracy_requirement") == owner_binding and
                set(owner_binding.values()).issubset(decision["authority_dependencies"]), "TRAINER_OWNER_ACCURACY_BINDING")
        # The historical decision used the withdrawal facts at decision time. A later withdrawal
        # affects the separate current assessment without rewriting the observed historical maximum.
        evidence_current = not (withdrawn or decision["baseline_withdrawals"] or
                                decision["baseline_withdrawn_promotion_authorities"] or decision["candidate_withdrawals"])
        accuracy = evaluate_owner_accuracy(governing, p, scores, roster_matched=roster_matches(governing, p, custody),
                                           evidence_current=evidence_current)
        require(accuracy == decision.get("owner_absolute_accuracy"), "TRAINER_OWNER_ACCURACY_EVIDENCE")
        if accuracy["status"] != "MET":
            failed.append("owner maximum absolute error " + accuracy["status"].lower())
    else:
        require(not any(k in decision for k in ("owner_absolute_accuracy", "owner_accuracy_requirement")) and
                "owner_accuracy_requirement" not in freeze, "TRAINER_OWNER_ACCURACY_BINDING")
    require(decision["reasons"] == failed and promoted == (not failed), "TRAINER_GATE_DECISION")


class TrainerUpdates:
    """A linear chain of external updates on the host-owned training SQLite store.

    Documentary bytes for the trainer artifact, configuration, execution environment,
    and both inference harnesses are content-addressed and retained. An origin signer
    and SQLite host are trust premises. Exact checkpoints remain with the caller.
    """

    def __init__(self, store, *, confirmation_lineage=None, scientific_protocols=None, shared_risk=None, interval_admission=None,
                 metrology_authorities=None):
        self.interval_admission = interval_admission
        require(type(store) is SQLiteTrainingStore, "TRAINER_STORE")
        self.store = store
        self.protocols = scientific_protocols
        if scientific_protocols is not None:
            from .scientific_training_protocol import ScientificTrainingProtocols
            require(type(scientific_protocols) is ScientificTrainingProtocols, "TRAINER_SCIENTIFIC_PROTOCOL_RESOLVER")
            if confirmation_lineage is None:
                confirmation_lineage = scientific_protocols.lineage
        self.gate = CheckpointPromotionGate(store, confirmation_lineage=confirmation_lineage,
                                           scientific_protocols=scientific_protocols, shared_risk=shared_risk,
                                           interval_admission=interval_admission, metrology_authorities=metrology_authorities)
        with store._lineage_transaction():
            con = store.connection
            con.execute("CREATE TABLE IF NOT EXISTS trainer_attempts (id TEXT PRIMARY KEY, campaign TEXT NOT NULL, "
                        "attempt_name TEXT NOT NULL, request BLOB NOT NULL, opened INTEGER NOT NULL, "
                        "receipt BLOB, trace BLOB, envelope BLOB, payload BLOB, signature BLOB, "
                        "UNIQUE(campaign,attempt_name))")
            con.execute("CREATE INDEX IF NOT EXISTS trainer_attempt_campaign ON trainer_attempts(campaign)")
            con.execute("CREATE TABLE IF NOT EXISTS trainer_update_files (id TEXT PRIMARY KEY, contents BLOB NOT NULL)")
            con.execute("CREATE TABLE IF NOT EXISTS decision_fit_inputs(attempt TEXT PRIMARY KEY REFERENCES trainer_attempts(id), "
                        "identities BLOB NOT NULL)")
            routed_selection.initialize(con)

    def _use(self, kind, digest, trust):
        return self.store.current_training_use(kind, digest, withdrawn=trust.withdrawn)

    def _files(self, d):
        return {d[k] for k in ("trainer_artifact", "config", "environment", "reference_harness", "alternate_harness")}

    def _inputs(self, d, trust):
        base = self._use("checkpoint", d["pre"], trust)
        if d["generation"] == 1:
            require(d["previous_update"] is None and base["manifest"]["host_supplied_baseline"], "TRAINER_INITIAL_BASELINE")
        for dataset in d["datasets"]:
            item = self._use("dataset", dataset, trust)
            if item["manifest"].get("format") == decision_dataset.FORMAT:
                require(item["manifest"]["trainer"] == d["trainer"], "DECISION_DATASET_EXPOSURE")
            require(raw_digest(canonical(item["manifest"])) == dataset and item["manifest"].get("records"),
                    "TRAINER_DATASET_BINDING")
        return base

    def _protocol_authority(self, d, trust, now, max_age, *, before_outcomes, historical_unwitnessed=False,
                            recorded=None, first_completion=False):
        # Existing jobs are bound to the event that reserved their exact request bytes.
        study = decision_study.for_fit(self.gate, d, trust, now, max_age, sealed=before_outcomes or first_completion,
                                       cutoff=recorded[1] if recorded else None)
        if study and recorded:
            decision_study.check_order(self.store.connection, study, *recorded)
        interval = routed_interval_fit.required_study(self.store.connection, d["campaign"], d["pre"])
        require(interval is None or (interval == d.get("scientific_protocol") and d.get("fit_replay") == interval_step.PROFILE),
                "TRAINER_OWNER_VERIFIED_UPDATE_REQUIRED")
        required = owner_criterion.learning_study(self.store.connection, d["campaign"], d["pre"])
        require(required is None or (required == d.get("scientific_protocol") and d.get("fit_replay") in (linear_fit.PROFILE, relu_fit.PROFILE, calibrated_fit.PROFILE)),
                "TRAINER_OWNER_VERIFIED_UPDATE_REQUIRED")
        if "scientific_protocol" not in d:
            return None
        require(self.protocols is not None, "TRAINER_SCIENTIFIC_PROTOCOL_REQUIRED")
        scope = self.protocols.require_for_training(
            d["scientific_protocol"], con=self.store.connection, checkpoint=d["pre"], datasets=d["datasets"],
            trainer=d["trainer"], trainer_artifact=d["trainer_artifact"], reference_harness=d["reference_harness"],
            trust=trust, now=now, max_age=max_age, before_outcomes=before_outcomes)
        require(scope["campaign"] == d["campaign"], "TRAINER_SCIENTIFIC_CAMPAIGN_MISMATCH")
        rule = scope.get("measured_study", {}).get("verified_learning")
        if rule is not None:
            require(required == d["scientific_protocol"] and d.get("fit_replay") == rule["fit_replay"],
                    "TRAINER_OWNER_VERIFIED_UPDATE_REQUIRED")
        if scope.get("routed_interval_learning"):
            require(interval == d["scientific_protocol"] and d.get("fit_replay") == interval_step.PROFILE,
                    "TRAINER_OWNER_VERIFIED_UPDATE_REQUIRED")
            if "transfer_design" in scope or (routed_selection.applies(d) and not historical_unwitnessed):
                routed_forecast.check_successor_roster(self.store.connection, scope, d["pre"])
        if d.get("fit_replay") == calibrated_fit.PROFILE:
            used = set(scope["authority_dependencies"]) | self._files(d) | {d["trainer"]}
            require(used.isdisjoint(trust.withdrawn | trust.advisories), "TRAINER_INPUT_WITHDRAWN")
        return scope

    def _fit_replay(self, d, protocol, pre, trust, now, max_age, **kwargs):
        if d["fit_replay"] == decision_fit.PROFILE:
            return decision_fit.replay(self.store, self.gate.lineage, d, pre, trust, now, max_age, **kwargs)
        if d["fit_replay"] == interval_step.PROFILE:
            return routed_interval_fit.replay(self.store, d, protocol, pre, trust=trust, now=now, max_age=max_age,
                                              admission=self.interval_admission, **kwargs)
        return measured_fit.replay(self.store, d, protocol, pre, **kwargs)

    def _previous_selection(self, d, trust, now, max_age, *, opened=None, pending=False, unavailable=None, attempt=None):
        """Authorize a live continuation or recheck the governing review of a recorded attempt."""
        if d["generation"] == 1:
            return
        con = self.store.connection
        rows = con.execute("SELECT id,request,receipt FROM trainer_attempts "
                           "WHERE campaign=? AND json_extract(CAST(receipt AS TEXT),'$.post')=?",
                           (d["campaign"], d["pre"]))
        prior = next((row for row in rows if raw_digest(row[2]) == d["previous_update"]), None)
        require(prior is not None, "TRAINER_ORDERED_ANCESTRY")
        previous_id, request, receipt = prior
        job = _draft(request)
        require(raw_digest(request) == previous_id and job["campaign"] == d["campaign"], "TRAINER_RECEIPT_BINDING")
        interval = routed_interval_fit.required_study(con, job["campaign"], job["pre"])
        study = routed_interval_fit.required_study if interval else owner_criterion.learning_study
        predecessor = interval or study(con, job["campaign"], job["pre"])
        decision_training = job.get("fit_replay") == decision_fit.PROFILE
        if predecessor is None and not decision_training:
            require(not routed_selection.required(con, d), "TRAINER_VERIFIED_SUCCESSOR_REQUIRED")
            return
        successor = study(con, d["campaign"], d["pre"])
        profiles = (interval_step.PROFILE,) if interval else (linear_fit.PROFILE, relu_fit.PROFILE, calibrated_fit.PROFILE)
        if decision_training:
            require("decision_study" not in job or ("decision_study" in d and
                    d["decision_study"] != job["decision_study"]), "DECISION_STUDY_SUCCESSOR_REQUIRED")
            require(d.get("fit_replay") == decision_fit.PROFILE and not (interval or successor),
                    "TRAINER_VERIFIED_SUCCESSOR_REQUIRED")
        else:
            require(successor is not None and successor != predecessor and successor == d.get("scientific_protocol")
                    and d.get("fit_replay") in profiles, "TRAINER_VERIFIED_SUCCESSOR_REQUIRED")
        head = con.execute("SELECT head,revision FROM promotion_heads WHERE campaign=?", (d["campaign"],)).fetchone()
        if opened is None:
            require(head and head[0] == d["pre"], "TRAINER_PREVIOUS_OUTPUT_NOT_SELECTED")
        rollbacks = set()
        at_revision = head[1] if opened is None else routed_selection.read(con, attempt)["selected_revision"]
        ok, _, _ = self.gate._selection_use(con, d["campaign"], d["pre"], trust, now, at_revision=at_revision,
                                             rollback_evidence=rollbacks)
        if opened is None:
            require(ok, "TRAINER_PREVIOUS_SELECTION_WITHDRAWN")
        result = con.execute("SELECT p.id,r.receipt,p.protocol FROM promotion_freezes p JOIN promotion_results r ON r.id=p.id "
                             "WHERE p.campaign=? AND p.candidate=?", (d["campaign"], d["pre"])).fetchone()
        require(result is not None, "TRAINER_PREVIOUS_OUTPUT_NOT_SELECTED")
        decision = decode(result[1])
        require(job["generation"] + 1 == d["generation"] and decision["status"] == "PROMOTED" and
                decision["review_action"] == "APPROVE" and decision["decided_at"] <= (now if opened is None else opened),
                "TRAINER_PREVIOUS_REVIEW")
        status = {"protocol":result[0], "reviewed_checkpoint":d["pre"], "selected_revision":at_revision,
                  "current":ok, "diagnostic":None if ok else "TRAINER_PREVIOUS_SELECTION_WITHDRAWN"}
        previous_plan = _protocol(result[2])
        signers = [previous_plan[role] for role in ("producer","adopter","evaluator","reviewer")]
        require(all(actor in trust.issuers for actor in signers), "TRAINER_PREVIOUS_REVIEW")
        keys = sorted(raw_digest(bytes.fromhex(trust.issuers[actor]["public_key"])) for actor in signers)
        selection = {"protocol":result[0], "decision":raw_digest(result[1]), "review_keys":keys,
                     "selected_revision":at_revision, "rollback_authority":sorted(rollbacks)}
        status["reservation"] = selection
        excluded = trust.withdrawn | trust.advisories
        if excluded.intersection({selection["decision"], *keys, *rollbacks, *decision["authority_dependencies"]}):
            require(opened is not None, "TRAINER_PREVIOUS_SELECTION_WITHDRAWN")
            ok = False
            status.update(current=False, diagnostic="TRAINER_PREVIOUS_SELECTION_WITHDRAWN")
        if opened is not None and (not head or head[0] != d["pre"] or (pending and head[1] != at_revision)):
            # Each candidate has at most one original promotion in a campaign. Rollback restores
            # a historical head. Following only accepted baseline->candidate edges from that head
            # excludes the abandoned branch, while retaining its common ancestors.
            ancestor = con.execute("""
                WITH RECURSIVE active(checkpoint) AS (
                    SELECT head FROM promotion_heads WHERE campaign=?
                    UNION
                    SELECT json_extract(CAST(f.protocol AS TEXT),'$.baseline')
                    FROM active a JOIN promotion_freezes f ON f.campaign=? AND f.candidate=a.checkpoint
                    JOIN promotion_results r ON r.id=f.id
                    WHERE json_extract(CAST(r.receipt AS TEXT),'$.status')='PROMOTED')
                SELECT 1 FROM active WHERE checkpoint=?""", (d["campaign"], d["campaign"], d["pre"])).fetchone()
            if not ancestor or pending:
                status.update(current=False, diagnostic=("TRAINER_PREVIOUS_SELECTION_ROLLED_BACK" if not ancestor
                                                        else "TRAINER_PREVIOUS_OUTPUT_NOT_SELECTED"))
        if opened is not None and (not ok or unavailable):
            if status["current"]:
                status.update(current=False, diagnostic=unavailable)
            return status
        audit = self.gate.audit(result[0])
        p = _protocol(audit["protocol_bytes"])
        require(identity(p) == result[0] and p["campaign"] == d["campaign"] and p["baseline"] == job["pre"] and p["candidate"] == d["pre"] and
                p["harness_digest"] == job["reference_harness"] and p["producer"] == job["trainer"], "TRAINER_PREVIOUS_REVIEW")
        draw = audit["freeze"].get("panel_draw")
        report, scores, checks = _scores(audit["report_bytes"], p, result[0], panel_draw=draw,
                                         calibration_cutoff=audit["signed_adoption"]["envelope"]["issued_at"])
        _roles(p, trust)
        for stored, subject, signer, purpose, action in (
            (audit["signed_adoption"], result[0], p["adopter"], "protocol-commitment", "ADOPT"),
            (audit["signed_report"], identity(report), p["evaluator"], "origin", "REPORT"),
            (audit["signed_review"], identity(report), p["reviewer"], "review", "APPROVE"),
        ):
            witness, blobs = _restore(stored)
            _signed(subject, signer, purpose, action, witness, blobs, trust, now, None)
        custody, eligible = self.gate._confirmation(con, promotion_panel.project(p, result[0], draw), trust, report=report, now=now)
        if decision_training:
            update = decision_fit.promotion_binding(self.gate, p, trust, now, max_age, cutoff=audit["freeze"]["adopted_at"])
            require(eligible and update and update == audit["freeze"].get("decision_training_update")
                    == decision.get("decision_training_update") and update["trainer_attempt"] == previous_id
                    and update["trainer_receipt"] == raw_digest(receipt), "TRAINER_PREVIOUS_REVIEW")
            _decision_history(con, audit, p, report, scores, checks, custody=custody)
            return status
        if interval:
            require(routed_forecast.enabled(p.get("observed_scoring", {})) and eligible and
                    checks.get("routed_owner_maximum_absolute_error") and
                    (draw is None or draw["sample_blocks"] == draw["population_blocks"]), "TRAINER_PREVIOUS_REVIEW")
            checkpoints = _unpack_observed({p[role]:report["observed_originals"][p[role]] for role in ("baseline","candidate")})
            update, dependencies = routed_forecast.check_update(self.gate, p, trust, now, max_age,
                cutoff=audit["freeze"]["adopted_at"], checkpoints=checkpoints, custody=custody)
            require(update == audit["freeze"].get("routed_training_update") == decision.get("routed_training_update")
                    and update["trainer_attempt"] == previous_id and update["trainer_receipt"] == raw_digest(receipt)
                    and update["scientific_protocol"] == predecessor and dependencies.issubset(decision["authority_dependencies"]),
                    "TRAINER_PREVIOUS_REVIEW")
            _decision_history(con, audit, p, report, scores, checks, custody=custody)
            return status
        # Recheck the exact signed external receipt, declared parent, three owner signatures,
        # recomputed fit and protected execution profile in the same snapshot as the head.
        manifest = self._use("checkpoint", d["pre"], trust)["manifest"]
        binding, previous, dependencies = owner_criterion.promotion_study(
            con, p, self.protocols, candidate_manifest=manifest, trust=trust, now=now, max_age=max_age,
            cutoff=audit["freeze"]["adopted_at"], store=self.store, report=report)
        require(binding and binding["trainer_attempt"] == previous_id and binding["trainer_receipt"] == raw_digest(receipt)
                and binding["scientific_protocol"] == predecessor and "verified_learning" in binding
                and not dependencies.intersection(trust.withdrawn), "TRAINER_PREVIOUS_REVIEW")
        _decision_history(con, audit, p, report, scores, checks, owner_binding=binding, governing=previous, custody=custody)
        require(eligible and decision["owner_absolute_accuracy"]["status"] == "MET", "TRAINER_PREVIOUS_REVIEW")
        return status

    def begin(self, raw, *, pre_checkpoint, artifacts, trust, now, max_age):
        """Host reserves a job before its signed terminal report; retries are idempotent."""
        _fresh(trust, now, max_age)
        d = _draft(raw)
        key = raw_digest(raw)
        require(_blob(pre_checkpoint) == d["pre"], "TRAINER_PRE_BYTES")
        files = self._files(d)
        require(type(artifacts) is dict and set(artifacts) == files
                and all(_blob(blob, limit=64_000_000) == k for k, blob in artifacts.items()), "TRAINER_ARTIFACT_BINDING")
        require(d["trainer"] in trust.issuers and "origin" in trust.issuers[d["trainer"]]["purposes"]
                and not (files | {key, d["trainer"]}) & trust.withdrawn, "TRAINER_ORIGIN_INELIGIBLE")
        with self.store._lineage_transaction():
            con = self.store.connection
            check_decision_public(con, d["pre"], pre_checkpoint, checkpoint=True)
            prior = con.execute("SELECT id,request,opened,receipt IS NOT NULL FROM trainer_attempts WHERE campaign=? AND attempt_name=?",
                                (d["campaign"], d["attempt_id"])).fetchone()
            if prior:
                require(prior[:2] == (key, raw), "TRAINER_ATTEMPT_CONFLICT")
                historical = {"opened": prior[2], "attempt": key} if "decision_study" in d and prior[3] else {}
                selection = self._previous_selection(d, trust, now, max_age, **historical)
                if routed_selection.required(con, d):
                    routed_selection.bind(con, key, selection["reservation"], first=False)
                if "fit_replay" in d:
                    protocol = self._protocol_authority(d, trust, now, max_age, before_outcomes=False, recorded=(key, prior[2]))
                    self._fit_replay(d, protocol, pre_checkpoint, trust, now, max_age, provided=artifacts)
                return key
            selection = self._previous_selection(d, trust, now, max_age)
            protocol = self._protocol_authority(d, trust, now, max_age, before_outcomes=True)
            if "fit_replay" in d:
                options = {"register_sources": True} if d["fit_replay"] == decision_fit.PROFILE else {}
                planned_fit = self._fit_replay(d, protocol, pre_checkpoint, trust, now, max_age, provided=artifacts, **options)
            base = self._inputs(d, trust)
            require(base["usable"] and all(self._use("dataset", ds, trust)["usable"] for ds in d["datasets"]),
                    "TRAINER_INPUT_WITHDRAWN")
            # Each series has one in-flight job. Independent campaigns may train concurrently.
            cursor = con.execute("SELECT request,receipt,envelope FROM trainer_attempts WHERE campaign=? ORDER BY rowid",
                                 (d["campaign"],))
            initial, need_pre, need_prev, generation, last_end = None, d["pre"], None, 1, 0
            for count, (request, terminal, env) in enumerate(cursor, start=1):
                require(count < 4096 and terminal is not None, "TRAINER_ATTEMPT_PENDING_OR_LIMIT")
                if initial is None:
                    initial = decode(request)
                    need_pre = initial["pre"]
                receipt = decode(terminal)
                if receipt["status"] == "completed":
                    need_prev, need_pre = raw_digest(terminal), receipt["post"]
                    generation += 1
                last_end = decode(env)["issued_at"]
            if initial is not None:
                require(d["trainer"] == initial["trainer"] and
                        ("scientific_protocol" in d) == ("scientific_protocol" in initial) and
                        d.get("fit_replay") == initial.get("fit_replay"), "TRAINER_SERIES_ORIGIN")
            require(d["pre"] == need_pre and d["previous_update"] == need_prev and d["generation"] == generation,
                    "TRAINER_ORDERED_ANCESTRY")
            require(now >= last_end, "TRAINER_ATTEMPT_ORDER")
            if d.get("fit_replay") == decision_fit.PROFILE:
                require(not con.execute("SELECT 1 FROM promotion_freezes WHERE campaign=? AND candidate=?",
                        (d["campaign"], planned_fit["expected_post"])).fetchone(), "DECISION_FIT_PROMOTION_ORDER")
                con.execute("INSERT OR IGNORE INTO trainer_update_files VALUES (?,?)", (d["pre"], pre_checkpoint))
            for k, blob in artifacts.items():
                check_decision_public(con, k, blob)
                con.execute("INSERT OR IGNORE INTO trainer_update_files VALUES (?,?)", (k, blob))
            con.execute("INSERT INTO trainer_attempts(id,campaign,attempt_name,request,opened) VALUES (?,?,?,?,?)",
                        (key, d["campaign"], d["attempt_id"], raw, now))
            if "decision_study" in d:
                decision_study.reserve_fit(con, d["decision_study"], key, now)
            if d.get("fit_replay") == decision_fit.PROFILE:
                con.execute("INSERT INTO decision_fit_inputs VALUES (?,?)", (key, canonical(planned_fit["fit_source_dependencies"])))
            if routed_selection.required(con, d):
                routed_selection.bind(con, key, selection["reservation"], first=True)
                routed_selection.parents(con, d, key)
            return key

    def fit_decisions(self, attempt, *, pre_checkpoint, trust, now, max_age):
        """Compute the candidate bytes for a reserved fit using the same rule as terminal verification."""
        _fresh(trust, now, max_age)
        with self.store._lineage_transaction():
            con = self.store.connection
            row = con.execute("SELECT request,receipt,opened FROM trainer_attempts WHERE id=?", (attempt,)).fetchone()
            require(row is not None and raw_digest(row[0]) == attempt and row[1] is None, "DECISION_FIT_PENDING_ATTEMPT")
            d = _draft(row[0])
            require(d.get("fit_replay") == decision_fit.PROFILE, "TRAINER_FIT_REPLAY_PROFILE")
            require(self._inputs(d, trust)["usable"] and (self._files(d) | {attempt, d["trainer"]}).isdisjoint(
                trust.withdrawn | trust.advisories), "TRAINER_INPUT_WITHDRAWN")
            self._previous_selection(d, trust, now, max_age)
            self._protocol_authority(d, trust, now, max_age, before_outcomes=True, recorded=(attempt, row[2]))
            return self._fit_replay(d, None, pre_checkpoint, trust, now, max_age, emit=True)

    def _rows(self, campaign):
        return self.store.connection.execute(
            "SELECT id,request,opened,receipt,trace,envelope,payload,signature FROM trainer_attempts "
            "WHERE campaign=? ORDER BY rowid", (campaign,))

    def _check_post(self, d, r, trust):
        if r["post"] is None:
            return True
        state = self._use("checkpoint", r["post"], trust)
        manifest = state["manifest"]
        require(manifest["parents"] == [d["pre"]] and manifest["datasets"] == d["datasets"]
                and manifest["host_supplied_baseline"] is False, "TRAINER_POST_ANCESTRY")
        return state["usable"]

    def finish(self, raw, *, pre_checkpoint, post_checkpoint, trace, envelope, attachments, trust, now, max_age):
        """Record signed completion, failure or abort; do not change any promotion pointer."""
        _fresh(trust, now, max_age)
        require(type(trace) is bytes and len(trace) <= LIMITS.bytes, "TRAINER_TRACE_BYTES")
        incoming = decode(raw, LIMITS)
        require(type(incoming) is dict and "attempt" in incoming, "TRAINER_RECEIPT_BINDING")
        key = incoming["attempt"]
        _digest(key)
        r = _terminal(raw, trace, key)
        require(_blob(pre_checkpoint) == r["pre"] and
                (post_checkpoint is None if r["post"] is None else _blob(post_checkpoint) == r["post"]), "TRAINER_CHECKPOINT_BYTES")
        with self.store._lineage_transaction():
            con = self.store.connection
            check_decision_public(con, r["pre"], pre_checkpoint, checkpoint=True)
            if post_checkpoint is not None:
                check_decision_public(con, r["post"], post_checkpoint, checkpoint=True)
            row = con.execute("SELECT request,opened,receipt,trace,envelope,payload,signature FROM trainer_attempts WHERE id=?", (key,)).fetchone()
            require(row is not None, "TRAINER_ATTEMPT_NOT_RESERVED")
            d = _draft(row[0])
            require(r["pre"] == d["pre"] and raw_digest(row[0]) == key, "TRAINER_RECEIPT_BINDING")
            witness = _attest(raw, envelope, attachments, d["trainer"], trust, now)
            require(row[1] < envelope["issued_at"], "TRAINER_ATTEMPT_ORDER")
            if r["status"] == "completed":
                historical = {"opened": row[1], "attempt": key} if "decision_study" in d and row[2] is not None else {}
                selection = self._previous_selection(d, trust, now, max_age, **historical)
                if routed_selection.required(con, d):
                    routed_selection.bind(con, key, selection["reservation"], first=False)
            self._inputs(d, trust)
            self._check_post(d, r, trust)
            fit = {}
            if "fit_replay" in d:
                try:
                    protocol = self._protocol_authority(d, trust, now, max_age, before_outcomes=False,
                        recorded=(key, row[1]), first_completion=row[2] is None and r["status"] == "completed")
                    require(not ({d["config"], key, raw_digest(raw), r["trace"]} & trust.withdrawn) and
                            self._check_post(d, r, trust), "TRAINER_INPUT_WITHDRAWN")
                    fit["fit_replay"] = self._fit_replay(d, protocol, pre_checkpoint, trust, now, max_age,
                                                       post=post_checkpoint, terminal=r)
                except VerificationError as error:
                    if not (d["fit_replay"] == decision_fit.PROFILE and r["status"] != "completed" and
                            _historically_unavailable(error, trust)):
                        raise
                    fit["fit_replay"] = {"profile": decision_fit.PROFILE, "parameter_transition_verified": False,
                                         "current_inputs_usable": False, "current_replay_diagnostic": error.code}
                if d["fit_replay"] in (interval_step.PROFILE, calibrated_fit.PROFILE) and r["status"] == "completed":
                    if row[2] is None:
                        fit_update_lineage.bind_checkpoint(self.store, d, protocol, r, envelope, raw, trust)
                    else:
                        require(fit_update_lineage.check_checkpoint(self.store, d, protocol, r, envelope, raw, trust),
                                "TRAINER_INPUT_WITHDRAWN")
                if r["status"] == "completed" and d["fit_replay"] not in (decision_fit.PROFILE, interval_step.PROFILE) and routed_selection.required(con, d):
                    routed_selection.measured_dependencies(con, d, key, r["post"], bind=row[2] is None)
                    require(self.store.current_training_use("checkpoint", r["post"],
                            withdrawn=trust.withdrawn | trust.advisories)["usable"], "TRAINER_INPUT_WITHDRAWN")
                if d["fit_replay"] == decision_fit.PROFILE and r["status"] == "completed":
                    require(con.execute("SELECT identities FROM decision_fit_inputs WHERE attempt=?", (key,)).fetchone()
                            == (canonical(fit["fit_replay"]["fit_source_dependencies"]),), "DECISION_FIT_ANCESTRY")
                    con.execute("INSERT OR IGNORE INTO trainer_update_files VALUES (?,?)", (r["post"], post_checkpoint))
                    require(decision_fit.checkpoint_dependencies(self.store, d, r, envelope, raw, trust, bind=row[2] is None),
                            "TRAINER_INPUT_WITHDRAWN")
            terminal = (raw, trace, canonical(envelope), witness["payload"], witness["signature"])
            if row[2] is not None:
                require(row[2:] == terminal, "TRAINER_TERMINAL_CONFLICT")
            else:
                con.execute("UPDATE trainer_attempts SET receipt=?,trace=?,envelope=?,payload=?,signature=? WHERE id=?", (*terminal, key))
            return {"attempt": key, "receipt": raw_digest(raw), "status": r["status"], "registered_post": r["post"],
                    "training_compute": r["totals"], "improvement_established": False, **fit}

    def _history(self, campaign, checkpoints, trust, now, max_age, *, retain_withdrawn=False):
        """Replay every declared attempt, including its cost, before assessing gains."""
        con = self.store.connection
        rows = self._rows(campaign)
        totals = dict.fromkeys(COUNTERS, 0)
        attempts, used_checkpoints, checked_files = [], set(), set()
        previous, expected_pre, generation, last_end = None, None, 1, 0
        chain_usable = True
        for key, request, opened, raw, trace, envelope_raw, payload, signature in rows:
            d = _draft(request)
            require(opened >= last_end and raw_digest(request) == key and d["campaign"] == campaign and d["generation"] == generation
                    and d["previous_update"] == previous and (expected_pre is None or d["pre"] == expected_pre),
                    "TRAINER_ORDERED_ANCESTRY")
            expected_pre = d["pre"]
            used_checkpoints.add(d["pre"])
            base = self._inputs(d, trust)
            unavailable = None
            interval = d.get("fit_replay") == interval_step.PROFILE
            capture = routed_selection.required(con, d)
            legacy_selection = capture and routed_selection.historical_without_reservation(con, key, d)
            try:
                protocol = self._protocol_authority(d, trust, now, max_age, before_outcomes=False,
                                                    historical_unwitnessed=retain_withdrawn and legacy_selection, recorded=(key, opened))
            except VerificationError as exc:
                # Reporting a historical reservation does not renew a withdrawn study or a
                # profile bound to a different trust snapshot. Live assessment stays strict.
                if not (retain_withdrawn and _archivable_fit_failure(self.store.connection, d, exc, trust)):
                    raise
                protocol = None
                unavailable = exc.code
            file_ids = self._files(d)
            for k in file_ids - checked_files:
                saved = self.store.connection.execute("SELECT contents FROM trainer_update_files WHERE id=?", (k,)).fetchone()
                require(saved and raw_digest(saved[0]) == k, "TRAINER_ARTIFACT_BINDING")
            checked_files.update(file_ids)
            usable = (unavailable is None and base["usable"] and all(self._use("dataset", ds, trust)["usable"] for ds in d["datasets"])
                      and not (file_ids | {key, d["trainer"]}) & trust.withdrawn)
            entry = {"attempt": key, "attempt_id": d["attempt_id"], "generation": generation, "pre": d["pre"], "opened_at": opened,
                     "datasets": d["datasets"], "previous_update": previous, "status": "pending", "post": None,
                     "scientific_protocol": protocol, **({"decision_study": d["decision_study"]} if "decision_study" in d else {})}
            if d["generation"] > 1:
                if legacy_selection:
                    require(retain_withdrawn, "TRAINER_SELECTION_RESERVATION")
                    unavailable, usable = "TRAINER_SELECTION_NOT_WITNESSED", False
                    selection = {"current":False, "diagnostic":unavailable}
                else:
                    selection = self._previous_selection(d, trust, now, max_age, opened=opened, pending=raw is None,
                                                         unavailable=unavailable, attempt=key)
                    if capture:
                        routed_selection.bind(con, key, selection["reservation"], first=False)
                if selection is not None:
                    entry["governing_selection"] = selection
                    usable = usable and selection["current"]
            fit_terminal = None
            if raw is not None:
                r = _terminal(raw, trace, key)
                fit_terminal = r
                env = decode(envelope_raw)
                last_end = env["issued_at"]
                attachments = {env["payload"]["sha256"]: payload, env["signature"]["sha256"]: signature}
                try:
                    _attest(raw, env, attachments, d["trainer"], trust, now)
                except VerificationError as exc:
                    if not (retain_withdrawn and _archivable_fit_failure(self.store.connection, d, exc, trust)):
                        raise
                    # Verify the exact Ed25519 signature, authority and signed content for the archive.
                    # No historical evidence obtained this way grants current training use.
                    archive_trust = TrustSnapshot(trust.as_of, trust.expires_at, trust.issuers, advisories=trust.advisories)
                    _attest(raw, env, attachments, d["trainer"], archive_trust, now)
                    unavailable, usable = exc.code, False
                require(opened < env["issued_at"] and r["pre"] == d["pre"], "TRAINER_ATTEMPT_ORDER")
                receipt_digest = raw_digest(raw)
                usable = self._check_post(d, r, trust) and usable and not {receipt_digest, r["trace"]} & trust.withdrawn
                if (interval or d.get("fit_replay") == calibrated_fit.PROFILE) and protocol is not None and r["status"] == "completed" and not legacy_selection:
                    usable = fit_update_lineage.check_checkpoint(self.store, d, protocol, r, env, raw, trust) and usable
                if d.get("fit_replay") == decision_fit.PROFILE and r["status"] == "completed":
                    usable = decision_fit.checkpoint_dependencies(self.store, d, r, env, raw, trust, bind=False) and usable
                if capture and not interval and d.get("fit_replay") != decision_fit.PROFILE and r["status"] == "completed" and not legacy_selection:
                    routed_selection.measured_dependencies(con, d, key, r["post"])
                    usable = usable and self.store.current_training_use("checkpoint", r["post"],
                            withdrawn=trust.withdrawn | trust.advisories)["usable"]
                entry.update(status=r["status"], post=r["post"], receipt=receipt_digest, costs=r["totals"], reason=r["reason"])
                for k in totals:
                    totals[k] += r["totals"][k]
                if r["post"] is not None:
                    used_checkpoints.add(r["post"])
                    expected_pre, previous = r["post"], receipt_digest
                    generation += 1
            if unavailable is not None:
                entry["historical_scientific_protocol"] = d.get("scientific_protocol")
                entry["fit_replay"] = {"profile":d["fit_replay"], "current_inputs_usable":False,
                                       "parameter_transition_verified":False, "current_replay_diagnostic":unavailable}
            elif "fit_replay" in d:
                require(type(checkpoints) is dict, "TRAINER_EXACT_HISTORY_BYTES")
                try:
                    entry["fit_replay"] = self._fit_replay(d, protocol, checkpoints.get(d["pre"]), trust, now, max_age,
                            post=checkpoints.get(entry["post"]) if entry["post"] else None, terminal=fit_terminal)
                except VerificationError as exc:
                    if not (retain_withdrawn and (interval or d["fit_replay"] == decision_fit.PROFILE) and _archivable_fit_failure(self.store.connection, d, exc, trust)):
                        raise
                    usable = False
                    entry["historical_scientific_protocol"] = d.get("scientific_protocol")
                    entry["fit_replay"] = {"profile": d["fit_replay"], "parameter_transition_verified": False,
                                           "current_replay_diagnostic": exc.code}
                if d["fit_replay"] == decision_fit.PROFILE and "fit_source_dependencies" in entry["fit_replay"]:
                    require(con.execute("SELECT identities FROM decision_fit_inputs WHERE attempt=?", (key,)).fetchone()
                            == (canonical(entry["fit_replay"]["fit_source_dependencies"]),), "DECISION_FIT_ANCESTRY")
                entry["fit_replay"]["current_inputs_usable"] = bool(usable)
            attempts.append(entry)
            chain_usable = chain_usable and bool(usable)
        require(attempts, "TRAINER_UNKNOWN_CAMPAIGN")
        require(type(checkpoints) is dict and set(checkpoints) == used_checkpoints
                and all(_blob(raw) == k for k, raw in checkpoints.items()), "TRAINER_EXACT_HISTORY_BYTES")
        return {"campaign": campaign, "attempts": attempts, "completed_updates": generation-1, "all_declared_costs": totals,
                "ancestry_current": chain_usable, "signer_attested_external_execution": any(a["status"] != "pending" for a in attempts),
                "execution_independently_observed": False, "unreported_attempts_excluded": False,
                "scientific_qualification_established": False, "promotion_authorized": False}

    def audit(self, campaign, *, checkpoints, trust, now, max_age):
        """Recheck raw checkpoint bytes, dataset lineage, signatures and counters after a restart."""
        _name(campaign)
        _fresh(trust, now, max_age)
        with self.store._lineage_transaction():
            return self._history(campaign, checkpoints, trust, now, max_age, retain_withdrawn=True)

    def release_review(self, campaign, *, checkpoints, ablations, trust, now, max_age):
        """Replay the whole history once, with a scoped assessment of every attempt."""
        _name(campaign)
        _fresh(trust, now, max_age)
        with self.store._lineage_transaction():
            history = self._history(campaign, checkpoints, trust, now, max_age, retain_withdrawn=True)
            require(type(ablations) is dict and ablations.keys() <= {
                row["attempt"] for row in history["attempts"] if row["status"] == "completed"
            }, "RSI_ACCEPTANCE_UNRELATED_ABLATION")
            reviews = []
            for entry in history["attempts"]:
                attempt = entry["attempt"]
                request, terminal = self.store.connection.execute(
                    "SELECT request,receipt FROM trainer_attempts WHERE id=?", (attempt,),
                ).fetchone()
                draft = _draft(request)
                try:
                    assessment = self._assess_review(entry, draft, terminal, history, None, checkpoints,
                                                     ablations.get(attempt), trust, now, max_age)
                except VerificationError as error:
                    if not (_historically_unavailable(error, trust)
                            or _archivable_fit_failure(self.store.connection, draft, error, trust)):
                        raise
                    reviews.append((draft, None, error.code))
                else:
                    reviews.append((draft, assessment, None))
            return history, reviews

    def assess_transfer(self, campaign, *, checkpoints, ablations=None, trust, now, max_age):
        """Review every recorded update on its own protected measurements under one database snapshot."""
        from .scientific_transfer import summarize_verified_transfer

        _name(campaign)
        _fresh(trust, now, max_age)
        if ablations is None:
            ablations = {}
        require(type(ablations) is dict, "TRAINER_TRANSFER_ABLATIONS")
        with self.store._lineage_transaction():
            con = self.store.connection
            history = self._history(campaign, checkpoints, trust, now, max_age, retain_withdrawn=True)
            completed = {e["attempt"] for e in history["attempts"] if e["status"] == "completed"}
            require(ablations.keys() <= completed, "TRAINER_TRANSFER_ABLATIONS")
            reviews = []
            for entry in history["attempts"]:
                if entry["status"] != "completed" or not entry.get("fit_replay", {}).get("parameter_transition_verified"):
                    reviews.append((entry, None))
                    continue
                request, terminal = con.execute("SELECT request,receipt FROM trainer_attempts WHERE id=?",
                                                (entry["attempt"],)).fetchone()
                job = _draft(request)
                try:
                    assessment = self._assess_review(entry, job, terminal, history, None, checkpoints,
                                                     ablations.get(entry["attempt"]), trust, now, max_age)
                except VerificationError as error:
                    if not _historically_unavailable(error, trust):
                        raise
                    reviews.append(({**entry, "review_diagnostic": error.code}, None))
                    continue
                reviews.append((entry, assessment))
            return summarize_verified_transfer(history, reviews)

    def evidence(self, attempt):
        """Export original attempt, configuration, trace and terminal signature from the host log."""
        _digest(attempt)
        with self.store._lineage_transaction():
            con = self.store.connection
            row = con.execute("SELECT request,receipt,trace,envelope,payload,signature FROM trainer_attempts WHERE id=?",
                              (attempt,)).fetchone()
            require(row is not None and raw_digest(row[0]) == attempt, "TRAINER_ATTEMPT_NOT_RESERVED")
            files = {}
            draft = _draft(row[0])
            for k in self._files(draft):
                data = con.execute("SELECT contents FROM trainer_update_files WHERE id=?", (k,)).fetchone()
                require(data and raw_digest(data[0]) == k, "TRAINER_ARTIFACT_BINDING")
                files[k] = data[0]
            env = decode(row[3]) if row[3] is not None else None
            attachments = {env["payload"]["sha256"]: row[4], env["signature"]["sha256"]: row[5]} if env else {}
            evidence = {"request": row[0], "receipt": row[1], "trace": row[2], "envelope": env,
                        "attachments": attachments, "artifacts": files}
            if routed_selection.required(con, draft):
                evidence["governing_selection"] = (None if routed_selection.historical_without_reservation(con, attempt, draft)
                                                    else routed_selection.read(con, attempt))
            return evidence

    def assess(self, attempt, protocol=None, *, checkpoints, ablation=None, trust, now, max_age):
        """Read the current promotion status and, after review, evaluate a completed update.

        A prospective decision comparison re-executes both checkpoints under both registered
        harnesses. For a separately reported ablation, verify joint signed feedback instead.
        """
        _digest(attempt)
        if protocol is not None:
            _digest(protocol)
        _fresh(trust, now, max_age)
        with self.store._lineage_transaction():
            con = self.store.connection
            found = con.execute("SELECT request,receipt FROM trainer_attempts WHERE id=?", (attempt,)).fetchone()
            require(found is not None, "TRAINER_ATTEMPT_NOT_RESERVED")
            d = _draft(found[0])
            history = self._history(d["campaign"], checkpoints, trust, now, max_age)
            entry = next(entry for entry in history["attempts"] if entry["attempt"] == attempt)
            return self._assess_review(entry, d, found[1], history, protocol, checkpoints, ablation, trust, now, max_age)

    def _assess_review(self, entry, d, terminal, history, protocol, checkpoints, ablation, trust, now, max_age):
        """Replay one review inside the transaction that verified the training history."""
        from .owner_criterion import evaluate_owner_accuracy, roster_matches, unresolved_accuracy
        from .promotion import original_dependencies
        from . import scientific_transfer

        con = self.store.connection
        attempt = entry["attempt"]
        governing = entry["scientific_protocol"]
        header = {"format": "scicert-external-update-assessment/1", "attempt": attempt, "attempt_status": entry["status"],
                  "receipt": entry.get("receipt"), "scientific_protocol": governing,
                  "training_protocol_transfers_to_post_checkpoint": False,
                  "independent_generalization_established": False, "scientific_qualification_established": False,
                  "training_protocol_scientific_criteria_established": False,
                  "execution_independently_observed": False, "promotion_authorized": False}
        if d.get("fit_replay") == decision_fit.PROFILE:
            header["decision_fit"] = entry.get("fit_replay")
            header["decision_harnesses_independently_executed"] = False
            header["decision_harness_evidence_current"] = False
        if "governing_selection" in entry:
            header["governing_selection"] = entry["governing_selection"]
        # Discover the canonical gate entry. Omitting its digest must not hide a refusal.
        frozen = con.execute("SELECT id FROM promotion_freezes WHERE campaign=? AND candidate=?",
                             (d["campaign"], entry["post"])).fetchone()
        require(protocol is None or frozen == (protocol,), "TRAINER_GATE_BINDING")
        protocol = frozen[0] if frozen else None
        unresolved = {"report": None, "ablation": None, "currently_selected": False, "promotion_scores": None,
                      "owner_absolute_accuracy": unresolved_accuracy("no-terminal-protected-evaluation"),
                      "promotion_reasons": [],
                      "protected_confirmation_checked": False, "ablation_bound_in_all_case_feedback": False,
                      "prospective_promotion_roster_matched": False, "evaluation_observations_excluded_from_trainer_materials": False,
                      "factorial_mean_utility_differences": None,
                      "factorial_measurement_status": "no-terminal-evaluation",
                      "reviewed_reference_harness_gain_on_adopted_suite": False,
                      "current_reference_harness_gain_supported_on_adopted_suite": False,
                      "positive_weight_gain_under_both_harnesses": False}
        if protocol is None:
            require(ablation is None, "TRAINER_NO_GATE_REPORT")
            return {**header, **unresolved, "protocol": None, "promotion_status": "NONE"}
        require(entry["status"] == "completed", "TRAINER_NOT_COMPLETED")
        r = decode(terminal)
        audit = self.gate.audit(protocol)
        p = _protocol(audit["protocol_bytes"])
        decision = audit["decision"]
        require(p["campaign"] == d["campaign"] and identity(p) == protocol
                and p["baseline"] == d["pre"] and p["candidate"] == r["post"] and p["producer"] == d["trainer"]
                and p["harness_digest"] == d["reference_harness"], "TRAINER_GATE_BINDING")
        if decision is None:
            require(ablation is None, "TRAINER_NO_GATE_REPORT")
            return {**header, **unresolved, "protocol": protocol, "promotion_status": "PENDING"}
        # Recompute the signed promotion metrics from the evaluator's retained bytes.
        _roles(p, trust)
        draw = audit["freeze"].get("panel_draw")
        report, scores, checks = _scores(audit["report_bytes"], p, protocol, panel_draw=draw,
                                         calibration_cutoff=audit["signed_adoption"]["envelope"]["issued_at"])
        for stored, subject, signer, purpose, action in (
            (audit["signed_adoption"], protocol, p["adopter"], "protocol-commitment", "ADOPT"),
            (audit["signed_report"], identity(report), p["evaluator"], "origin", "REPORT"),
            (audit["signed_review"], identity(report), p["reviewer"], "review", decision["review_action"]),
        ):
            env, att = _restore(stored)
            _signed(subject, signer, purpose, action, env, att, trust, now, None)
        factorial = scores.get("decision_factorial_harnesses")
        effects = factorial["effects"] if factorial else None
        if ablation is not None:
            effects = _ablation(ablation, attempt, d, p, report, executed=factorial)
        scope, scope_ok = self.gate._confirmation(con, promotion_panel.project(p, protocol, draw), trust, report=report, now=now)
        binding = None
        if governing and governing.get("measured_study", {}).get("promotion_measurements"):
            binding = {"trainer_attempt": attempt, "trainer_receipt": entry["receipt"],
                       "scientific_protocol": governing["scientific_protocol"], "criteria_digest": governing["criteria_digest"]}
            rule = governing["measured_study"].get("verified_learning")
            if rule:
                require(entry["fit_replay"]["parameter_transition_verified"], "PROMOTION_OWNER_VERIFIED_UPDATE_REQUIRED")
                binding["verified_learning"] = raw_digest(canonical(rule))
        _decision_history(con, audit, p, report, scores, checks, owner_binding=binding, governing=governing, custody=scope)
        if governing and "transfer_design" in governing:
            scientific_transfer.check_governing(governing, p)
        current, _, revoked = self.gate._selection_use(con, d["campaign"], r["post"], trust, now)
        retained = con.execute("SELECT head FROM promotion_heads WHERE campaign=?", (p["campaign"],)).fetchone()
        selected = retained is not None and retained[0] == r["post"]
        # Subsequent promotions may have advanced the head. Historical evidence survives,
        # while rolled-back or superseded checkpoints never gain a current-use recommendation.
        protected = scope_ok and scope["protected_confirmation_checked"]
        roster_matched = roster_matches(governing, p, scope)
        bound = protected and ablation is not None
        for proof in scope.get("case_custody", []):
            feedback = con.execute("SELECT declaration FROM lineage_feedback WHERE feedback=?", (proof["feedback"],)).fetchone()
            require(feedback is not None and identity(decode(feedback[0])) == proof["feedback"], "TRAINER_CUSTODY_BINDING")
            bound = bound and decode(feedback[0])["feedback"].get("ablation_digest") == raw_digest(ablation)
        ablation_id = raw_digest(ablation) if ablation is not None else None
        require(ablation_id not in trust.withdrawn, "TRAINER_ABLATION_WITHDRAWN")
        executed = bool(factorial and protected)
        supported = bool(protected and (bound or executed) and current and history["ancestry_current"] and not revoked
                         and (governing is None or roster_matched)
                         and decision["status"] == "PROMOTED" and all(checks.values())
                         and rational(effects["checkpoint_gain_reference_harness"]) > 0)
        complete_suite = draw is None or draw["sample_blocks"] == draw["population_blocks"]
        evidence = {protocol, identity(report), raw_digest(audit["report_bytes"]), raw_digest(audit["protocol_bytes"])}
        if d.get("fit_replay") == decision_fit.PROFILE:
            update = decision_fit.promotion_binding(self.gate, p, trust, now, max_age, cutoff=audit["freeze"]["adopted_at"])
            require(update and update == audit["freeze"].get("decision_training_update") == decision.get("decision_training_update")
                    and update["trainer_attempt"] == attempt, "DECISION_FIT_PROMOTION_BINDING")
            header["decision_training_update"] = update
            header["decision_comparison_conditions"] = decision_campaign.comparison_conditions(p, report, d)
            selected_cases = set(row["case"] for row in report["rows"])
            header["decision_confirmation_identities"] = sorted({pin for row in p["decision_scoring"]["cases"]
                if "decision_transfer" in p or row["case"] in selected_cases
                for pin in (row["family"], *row["protected_json"], *row["protected_json"].values())})
        evidence.update(original_dependencies(p))
        if "forward_proof" in p:
            certs = scores["forward_certificates"]
            required = forward_proof.authorities(certs) | {p["forward_proof"]["environment"]}
            required.update(scores["identification_comparison"]["source_dependencies"])
            evidence.update(required)
            header["forward_case_proofs"] = {name: identity(cert) for name, cert in certs.items()}
            header["forward_case_proofs_current"] = (trust.withdrawn | trust.advisories).isdisjoint(required)
        if "decision_scoring" in p:
            evidence.update(scores["identification_comparison"]["source_dependencies"])
        evidence_current = (current and history["ancestry_current"] and not evidence.intersection(trust.withdrawn)
                            and not decision.get("withdrawn_promotion_authorities"))
        if factorial is not None:
            require(d.get("decision_study") is not None and d["decision_study"] == header["decision_training_update"]["prospective_study"],
                    "DECISION_STUDY_HARNESS_BINDING")
            factorial_current = bool(executed and evidence_current and
                                     (trust.withdrawn | trust.advisories).isdisjoint(decision["authority_dependencies"]))
            header["decision_harnesses_independently_executed"] = executed
            header["decision_harness_evidence_current"] = factorial_current
            supported = supported and factorial_current and factorial["all_requirements_met"]
        gain_supported = supported and selected
        if "measurement_calibration" in p.get("observed_scoring",{}):
            require(decision.get("metrology") == audit["freeze"].get("metrology"), "METROLOGY_FREEZE_BINDING")
            try:
                metrology = self.gate._metrology(p,audit["freeze"],audit["signed_adoption"]["envelope"],trust,now)
            except VerificationError:
                evidence_current = False
            else:
                require(metrology is None or set(metrology["authority_dependencies"]) <= set(decision["authority_dependencies"]),
                        "METROLOGY_FREEZE_BINDING")
        routed = routed_forecast.enabled(p.get("observed_scoring", {}))
        if routed:
            update, authorities = routed_forecast.check_update(self.gate, p, trust, now, max_age,
                cutoff=audit["freeze"]["adopted_at"], checkpoints=checkpoints, custody=scope)
            require(audit["freeze"].get("routed_training_update") == decision.get("routed_training_update") == update
                    and update["trainer_attempt"] == attempt and authorities.issubset(decision["authority_dependencies"]),
                    "ROUTED_FORECAST_ANCESTRY")
            accuracy = routed_forecast.assess_accuracy(governing, p, scores["observed_comparison"],
                                roster_matched=roster_matched, current=evidence_current)
        else:
            accuracy = evaluate_owner_accuracy(governing, p, scores, roster_matched=roster_matched,
                                               evidence_current=evidence_current)
        return {**header, "protocol": protocol, "report": identity(report), "ablation": ablation_id,
                "promotion_originals": {
                    "protocol_sha256": raw_digest(audit["protocol_bytes"]),
                    "report_sha256": raw_digest(audit["report_bytes"]),
                    "trainer": d["trainer"],
                },
                "owner_absolute_accuracy": accuracy,
                "owner_accuracy_required_for_historical_selection": routed or "owner_accuracy_requirement" in decision,
                "training_protocol_scientific_criteria_established": accuracy["candidate_meets_threshold"] is True,
                "promotion_status": decision["status"], "currently_selected": selected,
                "promotion_reasons": decision["reasons"],
                "prospective_promotion_roster_matched": roster_matched,
                **({"owner_transfer_design": scores["scientific_transfer"]["design"],
                    "transfer_comparison_conditions": scientific_transfer.comparison_conditions(governing, d, p),
                    "transfer_evidence_current": evidence_current and
                        (trust.withdrawn | trust.advisories).isdisjoint(decision["authority_dependencies"])}
                   if governing and "transfer_design" in governing and protected and roster_matched else {}),
                "evaluation_observations_excluded_from_trainer_materials": bool(
                    protected and roster_matched and governing.get("evaluation_custody")),
                "protected_confirmation_checked": protected, "ablation_bound_in_all_case_feedback": bool(bound),
                "promotion_scores": scores, "factorial_mean_utility_differences": effects,
                "factorial_measurement_status": ("executed-protected-decision-harnesses" if executed else
                                                "custody-bound-evaluator-report" if bound else
                                                "unconfirmed-reported-values" if effects else "not-supplied"),
                **({"panel_draw": draw, "reviewed_reference_harness_gain_on_sample": supported,
                    "current_reference_harness_gain_supported_on_sample": gain_supported} if draw is not None else {}),
                "reviewed_reference_harness_gain_on_adopted_suite": supported and complete_suite,
                "current_reference_harness_gain_supported_on_adopted_suite": gain_supported and complete_suite,
                "positive_weight_gain_under_both_harnesses": gain_supported and rational(effects["checkpoint_gain_alternate_harness"]) > 0}


def _ablation(raw, attempt, d, p, report, *, executed=None):
    v = _read(raw, ("format", "attempt", "protocol", "baseline", "candidate", "reference_harness", "alternate_harness",
                    "suite_digest", "arms", "rows"))
    require(v["format"] == ABLATION and v["attempt"] == attempt and v["protocol"] == identity(p)
            and v["baseline"] == p["baseline"] and v["candidate"] == p["candidate"] and v["suite_digest"] == p["suite_digest"]
            and all(v[k] == d[k] for k in ("reference_harness", "alternate_harness")), "TRAINER_ABLATION_BINDING")
    _fields(v["arms"], ARM_FIELDS, "TRAINER_ABLATION_ARMS")
    for arm in ARM_FIELDS:
        model, harness = arm.split("_")
        expected = {"checkpoint": p[model], "harness": d[harness+"_harness"], "inference_budget": p["inference_budget"],
                    "tool_budget": p["tool_budget"]}
        require(canonical(v["arms"][arm]) == canonical(expected), "TRAINER_ABLATION_UNMATCHED")
    require(type(v["rows"]) is list and len(v["rows"]) == len(report["rows"]), "TRAINER_ABLATION_COVERAGE")
    if executed is not None:
        measured = [{k: row[k] for k in ("case", *ARM_FIELDS)} for row in executed["rows"]]
        require(canonical(v["rows"]) == canonical(measured), "TRAINER_ABLATION_EXECUTION_MISMATCH")
        return executed["effects"]
    sums = dict.fromkeys(ARM_FIELDS, Fraction(0))
    for row, scored in zip(v["rows"], report["rows"], strict=True):
        _fields(row, ("case", *ARM_FIELDS), "TRAINER_ABLATION_ROW")
        require(row["case"] == scored["case"] and row["baseline_reference"] == scored["baseline_utility"]
                and row["candidate_reference"] == scored["candidate_utility"], "TRAINER_ABLATION_REFERENCE")
        for arm in ARM_FIELDS:
            value = rational(row[arm], 128)
            require(0 <= value <= 1, "TRAINER_ABLATION_UTILITY")
            sums[arm] += value
            require(sums[arm].denominator.bit_length() <= 2048, "TRAINER_ABLATION_PRECISION")
    br, cr, ba, ca = (sums[k] / len(v["rows"]) for k in ARM_FIELDS)
    return {"checkpoint_gain_reference_harness": format_q(cr-br), "checkpoint_gain_alternate_harness": format_q(ca-ba),
            "harness_gain_baseline_checkpoint": format_q(ba-br), "harness_gain_candidate_checkpoint": format_q(ca-cr),
            "checkpoint_harness_interaction": format_q((ca-ba)-(cr-br))}
