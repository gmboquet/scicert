"""Open independently selected RSI originals for installed release replay."""
from contextlib import closing, contextmanager
from pathlib import Path
import re
import sqlite3
from tempfile import TemporaryDirectory

from ..campaign.lineage import TrainingLineage
from ..campaign.shared_promotion_risk import SharedPromotionRisk
from ..campaign.trainer_updates import TrainerUpdates
from ..core.budget import Limits
from ..core.codec import decode, raw_digest
from ..core.errors import require
from ..core.registry_persistence import PersistentUnifiedAdmissionRegistry
from ..policy import trainer_cli
from ..policy.native_scalar_training import PROFILE as NATIVE_SCALAR_PROFILE
from ..policy.training_admission import AdmissionCustody, AdmissionInputs, TrainingAdmission
from ..policy.training_import import DURABLE_CONSUMER_VERSION, SQLiteTrainingStore
from ..policy.trust_snapshot import TrustSnapshot
from .host_originals import HostOriginals
from .rsi_acceptance import (
    Conformance, EvaluatorReview, RSIStageInputs, TrainingDirection, Workload,
    _conformance_request, _require_general_execution,
)
from .rsi_promotion import PromotionRehearsal
from .rsi_transfer import ExecutionObservations
from .workload_measurement import RetainedHostJob


FORMAT = "scicert-rsi-acceptance-host/1"
APPROVAL_LIMITS = Limits(bytes=2 * 1024 * 1024)
CHECKPOINT_LIMIT = 512 * 1024 * 1024
_PIN = re.compile(r"sha256:[0-9a-f]{64}")
_REQUIRED = {"format", "subject", "store", "checkpoints", "records"}
_OPTIONAL = {
    "admission_lineage", "shared_risk", "scientific", "metrology_authorities", "ablations", "review",
    "workload", "conformance", "direction", "native_environment_sha256", "campaign_issuer_ids", "admission_issuer_ids",
    "execution_observations", "promotion_rehearsal", "evaluator_registries",
}
_RECORD_BYTES = {"source", "request", "contract", "authority", "observation", "execution", "generation_manifest"}
_EXTRA_RECORD_BYTES = {"measurement_origin", "acquisition_attachments", "numerical_review"}


def read_host_approval(raw, expected_sha256):
    require(type(raw) is bytes and len(raw) <= APPROVAL_LIMITS.bytes and raw_digest(raw) == expected_sha256,
            "RSI_ACCEPTANCE_HOST_APPROVAL", "The manifest differs from the independently selected bytes")
    doc = decode(raw, APPROVAL_LIMITS)
    require(type(doc) is dict and _REQUIRED <= doc.keys() <= _REQUIRED | _OPTIONAL and doc["format"] == FORMAT,
            "RSI_ACCEPTANCE_HOST_APPROVAL")
    spec = doc.get("conformance")
    if spec is not None:
        required = {"request", "attestations", "attachments", "reviewer"}
        require(type(spec) is dict, "RSI_ACCEPTANCE_CONFORMANCE_INPUTS")
        _require_general_execution(spec.get("pilot_execution"))
        require(required <= spec.keys() <= required | {"pilot_execution"}, "RSI_ACCEPTANCE_CONFORMANCE_INPUTS")
    pin = doc.get("native_environment_sha256")
    require(pin is None or type(pin) is str and _PIN.fullmatch(pin), "RSI_ACCEPTANCE_NATIVE_ENVIRONMENT")
    return doc


def _envelopes(originals, refs):
    require(type(refs) is dict, "RSI_ACCEPTANCE_ENVELOPES")
    return {key: decode(originals.read(ref)) for key, ref in refs.items()}


def _stage_trust(trust, names):
    if names is None:
        return trust
    issuers = trust.issuers
    require(type(names) is list and all(type(name) is str and name in issuers for name in names)
            and len(names) == len(set(names)), "RSI_ACCEPTANCE_STAGE_ISSUERS")
    return TrustSnapshot(trust.as_of, trust.expires_at, {name: issuers[name] for name in names},
                         trust.withdrawn, trust.advisories)


def _evaluator_registry(originals, destination, spec, *, trust, now, max_age):
    if spec is None:
        return None
    require(type(spec) is dict and spec.keys() == {"snapshot", "store", "head"}
            and all(type(spec[key]) is str and _PIN.fullmatch(spec[key]) for key in ("store", "head")),
            "RSI_ACCEPTANCE_EVALUATOR_REGISTRY")
    registry_path = originals.database(spec["snapshot"], destination)
    return PersistentUnifiedAdmissionRegistry(
        registry_path, store=spec["store"], expected_head=spec["head"],
        trust=trust, now=now, max_age=max_age,
    )


def _records(originals, records, custody, candidate, backend):
    require(type(records) is dict, "RSI_ACCEPTANCE_RECORDS")
    result = {}
    for key, record in records.items():
        require(type(record) is dict and _RECORD_BYTES <= record.keys() <= _RECORD_BYTES | _EXTRA_RECORD_BYTES,
                "RSI_ACCEPTANCE_RECORDS")
        direct = _RECORD_BYTES | ({"measurement_origin"} if "measurement_origin" in record else set())
        values = {name: originals.read(record[name]) for name in sorted(direct)}
        if "acquisition_attachments" in record:
            values["acquisition_attachments"] = originals.material(record["acquisition_attachments"])
        if "numerical_review" in record:
            values["numerical_review"] = trainer_cli.numerical_review(
                originals.folder, record["numerical_review"], read_original=originals.read,
            )
        contract = decode(values["contract"])
        require(type(contract) is dict, "RSI_ACCEPTANCE_RECORDS")
        result[key] = AdmissionInputs(**values, checker_build=candidate["build_digest"],
                                      custody=custody,
                                      native_backend=backend if contract.get("required_profile") == NATIVE_SCALAR_PROFILE else None)
    return result


def _read_conformance(originals, spec, subject, trust):
    if spec is None:
        return None
    request = originals.read(spec["request"])
    require(raw_digest(request) == subject.get("conformance_request"), "RSI_ACCEPTANCE_CONFORMANCE_REQUIRED")
    _conformance_request(request)
    return Conformance(
        request, _envelopes(originals, spec["attestations"]), originals.material(spec["attachments"]),
        spec["reviewer"], trust,
    )


def _stages(originals, doc, trust, *, conformance):
    read = originals.read
    result = {"conformance": conformance}
    if (review := doc.get("review")) is not None:
        fields = {"record", "protocol", "covariance_source", "signatures", "attachments"}
        require(type(review) is dict and fields <= review.keys() <= fields | {"issuer_ids"},
                "RSI_ACCEPTANCE_REVIEW_INPUTS")
        result["review"] = EvaluatorReview(
            read(review["record"]), read(review["protocol"]), read(review["covariance_source"]),
            _envelopes(originals, review["signatures"]), originals.material(review["attachments"]),
            _stage_trust(trust, review.get("issuer_ids")),
        )
    if (direction := doc.get("direction")) is not None:
        require(type(direction) is dict and set(direction) == {"director", "signatures", "attachments"},
                "RSI_ACCEPTANCE_DIRECTION_INPUTS")
        result["direction"] = TrainingDirection(direction["director"], _envelopes(originals, direction["signatures"]),
                                                originals.material(direction["attachments"]), trust)
    if (observations := doc.get("execution_observations")) is not None:
        require(type(observations) is dict and set(observations) == {"observer", "attestations", "attachments"},
                "RSI_TRANSFER_EXECUTION_OBSERVATIONS_REQUIRED")
        result["execution_observations"] = ExecutionObservations(
            observations["observer"], _envelopes(originals, observations["attestations"]),
            originals.material(observations["attachments"]),
        )
    if (rehearsal := doc.get("promotion_rehearsal")) is not None:
        require(type(rehearsal) is dict and set(rehearsal) == {
            "request", "withdrawal_authority", "withdrawal_attestation", "rollback", "rollback_attestation", "attachments",
        }, "RSI_PROMOTION_REHEARSAL_FIELDS")
        result["promotion_rehearsal"] = PromotionRehearsal(
            read(rehearsal["request"]), rehearsal["withdrawal_authority"], decode(read(rehearsal["withdrawal_attestation"])),
            read(rehearsal["rollback"]), decode(read(rehearsal["rollback_attestation"])), originals.material(rehearsal["attachments"]),
        )
    if (workload := doc.get("workload")) is not None:
        require(type(workload) is dict and set(workload) == {"protocol", "report", "jobs"}
                and type(workload["jobs"]) is dict, "RSI_ACCEPTANCE_WORKLOAD_INPUTS")
        jobs = {}
        for key, job in workload["jobs"].items():
            require(type(job) is dict and set(job) == {"entry", "source", "environment_sha256"},
                    "RSI_ACCEPTANCE_WORKLOAD_INPUTS")
            jobs[key] = RetainedHostJob(job["entry"], read(job["source"]), job["environment_sha256"])
        result["workload"] = Workload(read(workload["protocol"]), read(workload["report"]), jobs)
    return result


@contextmanager
def open_rsi_stage_inputs(folder, raw, approved_sha256, *, candidate, trust, now, max_age,
                          backend=None, unavailable=()):
    """Reopen a host packet in disposable SQLite copies for the current release."""
    doc = read_host_approval(raw, approved_sha256)
    require(isinstance(trust, TrustSnapshot) and trust.fresh(now, max_age), "RSI_ACCEPTANCE_STALE_TRUST")
    restricted = (trust.withdrawn | trust.advisories).union(unavailable)
    environment = doc.get("native_environment_sha256")
    require(backend is None or backend.proof_environment.identity == environment, "RSI_ACCEPTANCE_NATIVE_ENVIRONMENT")
    require(approved_sha256 not in restricted and (backend is None or environment not in restricted),
            "RSI_ACCEPTANCE_RESTRICTED_ORIGINAL")
    originals = HostOriginals(folder, diagnostic_prefix="RSI_ACCEPTANCE", unavailable=restricted)
    selection = originals.read(doc["subject"])
    subject = decode(selection)
    require(type(subject) is dict and subject.get("candidate") == candidate, "RSI_ACCEPTANCE_CANDIDATE")
    conformance = _read_conformance(originals, doc.get("conformance"), subject, trust)
    checkpoints = originals.material(doc["checkpoints"], limit=CHECKPOINT_LIMIT)
    ablations = doc.get("ablations", {})
    require(type(ablations) is dict, "RSI_ACCEPTANCE_ABLATIONS")
    ablations = {key: originals.read(ref) for key, ref in ablations.items()}
    campaign_trust = _stage_trust(trust, doc.get("campaign_issuer_ids"))
    admission_trust = _stage_trust(trust, doc.get("admission_issuer_ids"))
    registry_specs = doc.get("evaluator_registries", {})
    require(type(registry_specs) is dict and registry_specs.keys() <= {"campaign", "admission"}
            and all(type(spec) is dict for spec in registry_specs.values()),
            "RSI_ACCEPTANCE_EVALUATOR_REGISTRY")
    with TemporaryDirectory(prefix="scicert-rsi-acceptance-") as directory:
        work = Path(directory)
        stages = _stages(originals, doc, trust, conformance=conformance)
        store_path = originals.database(doc["store"], work / "campaign.sqlite")
        with closing(sqlite3.connect(store_path.as_uri() + "?mode=ro", uri=True)) as metadata:
            tables = {name for (name,) in metadata.execute("SELECT name FROM sqlite_master WHERE type='table'")}
            require({"training_store_metadata", "trainer_attempts"} <= tables and "shared_registry" not in tables,
                    "RSI_ACCEPTANCE_SNAPSHOT_REQUIRED")
            require(metadata.execute("SELECT value FROM training_store_metadata WHERE key='consumer_version'").fetchone()
                    == (DURABLE_CONSUMER_VERSION,), "RSI_ACCEPTANCE_SNAPSHOT_REQUIRED")
        shared_risk = None
        if (risk := doc.get("shared_risk")) is not None:
            require(type(risk) is dict and set(risk) == {"snapshot", "registry"} and type(risk["registry"]) is str
                    and _PIN.fullmatch(risk["registry"]), "RSI_ACCEPTANCE_SHARED_RISK")
            require(risk["snapshot"] != doc["store"], "SHARED_RISK_SEPARATE_DATABASE")
            shared_risk = SharedPromotionRisk(originals.database(risk["snapshot"], work / "shared-risk.sqlite"),
                                             expected_identity=risk["registry"])
        campaign_registry = _evaluator_registry(
            originals, work / "campaign-evaluator.sqlite", registry_specs.get("campaign"),
            trust=campaign_trust, now=now, max_age=max_age,
        )
        admission_registry = _evaluator_registry(
            originals, work / "admission-evaluator.sqlite", registry_specs.get("admission"),
            trust=admission_trust, now=now, max_age=max_age,
        )
        with closing(SQLiteTrainingStore(store_path)) as store:
            confirmation = TrainingLineage(store_path, evaluator_registry=campaign_registry)
            lineage_ref = doc.get("admission_lineage")
            if lineage_ref is None and not registry_specs:
                lineage = confirmation
            else:
                lineage_path = store_path if lineage_ref is None else originals.database(
                    lineage_ref, work / "admission.sqlite",
                )
                lineage = TrainingLineage(lineage_path, evaluator_registry=admission_registry)
            custody = AdmissionCustody(lineage, admission_trust, now, max_age)
            records = _records(originals, doc["records"], custody, candidate, backend)
            protocols = trainer_cli._scientific(
                originals.folder, doc.get("scientific"), confirmation,
                {"trust": campaign_trust, "now": now, "max_age": max_age}, read_original=originals.read,
            )
            updates = TrainerUpdates(
                store, confirmation_lineage=confirmation, scientific_protocols=protocols, shared_risk=shared_risk,
                interval_admission=TrainingAdmission(records.__getitem__), metrology_authorities=doc.get("metrology_authorities"),
            )
            yield RSIStageInputs(selection, raw_digest(selection), updates, checkpoints, records,
                                 ablations=ablations, host_approval_sha256=approved_sha256,
                                 campaign_trust=campaign_trust, native_backend=backend, **stages)
