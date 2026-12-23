"""Host files for the public external-trainer commands.

The operator supplies a host manifest using scicert-trainer-cli-host/1,
with store and trust_snapshot paths, checker_build, max_trust_age, a single
operation, and a scientific profile registry with optional interval_records. Each original
material is {path,sha256} relative to the manifest directory. Paths in signed
candidate data are never used to locate evidence. No executable is launched.

The optional shared_risk object contains the coordinator path and its registry
identity. Only risk-registry-init accepts a null identity to bootstrap a new
dedicated file. Later actions use the returned identity to reopen that registry.
"""
from pathlib import Path
from contextlib import closing
import re
import sqlite3
import time

from ..campaign.lineage import TrainingLineage
from ..campaign.promotion import CheckpointPromotionGate
from ..campaign.scientific_training_protocol import ROLES, ScientificTrainingProtocols
from ..campaign.shared_promotion_risk import SharedPromotionRisk
from ..campaign.trainer_updates import TrainerUpdates
from ..core.codec import canonical, decode, raw_digest
from ..core.errors import require
from ..core.identity import build_identity
from ..core.profile_registry import ProfileRegistry
from .training_import import DURABLE_CONSUMER_VERSION
from .trust_snapshot import TrustSnapshot

HOST = "scicert-trainer-cli-host/1"
REGISTRY_ACTIONS = {"risk-registry-init", "risk-family-register", "risk-family-audit"}
ACTIONS = {
    "risk-registry-init": "Initialize or reopen a dedicated shared testing-risk registry",
    "risk-family-register": "Register the signed allocation for a shared family of comparisons",
    "risk-family-audit": "Verify the shared family allocation and every charged comparison",
    "holdout-register": "Register the custodian's signed confirmation inventory",
    "exposure-record": "Record a signed training exposure or an authorized protected case opening",
    "feedback-record": "Record the evaluator's signed feedback for an exact exposure",
    "study-adopt": "Adopt a scientific training study with the signed owner decisions and original materials",
    "decision-study-adopt": "Freeze scientific decision training and protected transfer criteria before fitting",
    "decision-dataset-admit": "Admit protected-fit scientific decision cases for a named trainer",
    "trainer-fit-decisions": "Compute the scientific decision tree for a reserved training update",
    "trainer-begin": "Reserve an external trainer attempt with its original inputs",
    "trainer-finish": "Record an externally signed terminal outcome and observed counters",
    "trainer-audit": "Replay a campaign against its original checkpoint bytes",
    "trainer-transfer": "Compare protected scientific results and costs across every recorded update",
    "trainer-assess": "Assess a completed attempt under the host's retained promotion evidence",
    "promotion-witness-draw": "Register an independent signed observation of the frozen draw before opening cases",
    "promotion-adopt": "Freeze a comparison under the host's signed adoption",
    "promotion-certify-frame": "Recheck the signed finite decision frame with a host-approved Lean kernel",
    "promotion-score": "Compute the signable evaluation of the registered protected cases",
    "promotion-decide": "Verify a report and its independent evaluator and reviewer signatures",
    "promotion-current": "Read the selected checkpoint and its current eligibility",
    "promotion-rollback": "Restore a previous checkpoint under signed independent review",
}
_FIELDS = {
    "risk-registry-init": set(),
    "risk-family-register": {"family", "envelope", "attachments"},
    "risk-family-audit": {"family"},
    "holdout-register": {"declaration", "envelope", "attachments"},
    "exposure-record": {"declaration", "envelope", "attachments"},
    "feedback-record": {"declaration", "envelope", "attachments"},
    "study-adopt": {"protocol", "decisions", "attachments"},
    "decision-study-adopt": {"study", "envelope", "attachments"},
    "decision-dataset-admit": {"dataset", "envelope", "attachments", "originals"},
    "trainer-fit-decisions": {"attempt", "pre_checkpoint"},
    "trainer-begin": {"request", "pre_checkpoint", "artifacts"},
    "trainer-finish": {"receipt", "pre_checkpoint", "post_checkpoint", "trace", "envelope", "attachments"},
    "trainer-audit": {"campaign", "checkpoints"},
    "trainer-transfer": {"campaign", "checkpoints", "ablations"},
    "trainer-assess": {"attempt", "promotion_protocol", "checkpoints", "ablation"},
    "promotion-witness-draw": {"protocol", "envelope", "attachments"},
    "promotion-adopt": {"protocol", "envelope", "attachments"},
    "promotion-score": {"protocol", "originals", "exposures", "uncertainty_losses"},
    "promotion-decide": {"report", "evaluator_envelope", "reviewer_envelope", "review_action", "attachments"},
    "promotion-certify-frame": {"protocol"},
    "promotion-current": {"campaign"},
    "promotion-rollback": {"request", "envelope", "attachments"},
}


def _fields(doc, fields, code):
    require(type(doc) is dict and set(doc) == fields, code)


def _digest(key):
    require(type(key) is str and re.fullmatch("sha256:[a-f0-9]{64}", key), "TRAINER_CLI_DIGEST")


def _path(base, name):
    require(type(name) is str and name and not Path(name).is_absolute(), "TRAINER_CLI_PATH")
    p = (base / name).resolve(strict=True)
    require(p.is_relative_to(base) and p.is_file(), "TRAINER_CLI_PATH")
    return p


def _shared_registry(base, worker, spec, action):
    if spec is None:
        require(action not in REGISTRY_ACTIONS, "TRAINER_CLI_SHARED_RISK_REQUIRED")
        return None
    _fields(spec, {"path", "registry"}, "TRAINER_CLI_SHARED_RISK")
    name, pin = spec["path"], spec["registry"]
    if pin is None:
        require(action == "risk-registry-init", "TRAINER_CLI_SHARED_RISK_IDENTITY")
    else:
        _digest(pin)
    require(type(name) is str and name and not Path(name).is_absolute(), "TRAINER_CLI_PATH")
    path = (base / name).resolve()
    require(path.is_relative_to(base) and path.parent.is_dir() and
            (path.is_file() or (pin is None and not path.exists())), "TRAINER_CLI_PATH")
    # SQLite can create sidecars at these exact names on either connection.
    siblings = ("", "-journal", "-wal", "-shm")
    worker_files = {Path(str(worker) + lock + suffix) for lock in ("", ".import-lock") for suffix in siblings}
    registry_files = {Path(str(path) + suffix) for suffix in siblings}
    require(all(not companion.is_symlink() for companion in registry_files - {path}), "TRAINER_CLI_PATH")
    if pin is None and (not path.exists() or not path.stat().st_size):
        require(not any(companion.exists() for companion in registry_files - {path}), "SHARED_RISK_REGISTRY_HISTORY")
    require(worker_files.isdisjoint(registry_files) and
            not any(a.samefile(b) for a in worker_files if a.exists() for b in registry_files if b.exists()),
            "SHARED_RISK_SEPARATE_DATABASE")
    # Check the worker before opening it for training writes, including a swapped pair of registry files.
    with closing(sqlite3.connect(worker.as_uri() + "?mode=ro", uri=True)) as con:
        require(not con.execute("SELECT 1 FROM sqlite_master WHERE name='shared_registry'").fetchone(),
                "SHARED_RISK_SEPARATE_DATABASE")
        if worker.stat().st_size:
            require(con.execute("SELECT 1 FROM sqlite_master WHERE type='table' AND name='training_store_metadata'").fetchone()
                    and con.execute("SELECT value FROM training_store_metadata WHERE key='consumer_version'").fetchone() ==
                    (DURABLE_CONSUMER_VERSION,), "TRAINER_CLI_STORE")
    return SharedPromotionRisk(path, expected_identity=pin)


def _document(path):
    with path.open("rb") as stream:
        raw = stream.read(4_000_001)
    require(len(raw) <= 4_000_000, "BYTE_LIMIT")
    return decode(raw)


def _original(base, ref):
    _fields(ref, {"path", "sha256"}, "TRAINER_CLI_ORIGINAL")
    _digest(ref["sha256"])
    raw = _path(base, ref["path"]).read_bytes()
    require(raw_digest(raw) == ref["sha256"], "TRAINER_CLI_ORIGINAL_DIGEST")
    return raw


def _materials(base, refs, *, read_original=_original):
    require(type(refs) is dict, "TRAINER_CLI_MATERIALS")
    result = {}
    for key, ref in refs.items():
        _fields(ref, {"path", "sha256"}, "TRAINER_CLI_ORIGINAL")
        require(key == ref["sha256"], "TRAINER_CLI_ORIGINAL_DIGEST")
        result[key] = read_original(base, ref)
    return result


def frame_conditions(manifest):
    from ..campaign.decision_campaign import frame_conditions as prepare

    path = manifest.resolve(strict=True)
    doc = _document(path)
    _fields(doc, {"format", "protocol", "originals"}, "DECISION_FRAME_MANIFEST")
    require(doc["format"] == "scicert-decision-frame-originals/1", "DECISION_FRAME_MANIFEST")
    pins = prepare(_original(path.parent, doc["protocol"]), _materials(path.parent, doc["originals"]))
    return {"case_conditions": pins}


def prepare_source_study(manifest):
    """Resolve custody files locally and produce exactly the bytes the independent adopter signs."""
    from ..campaign import source_decision_study

    path = manifest.resolve(strict=True)
    doc = _document(path)
    required = {"format", "source", "binding", "fit", "evaluation"}
    optional = {"modules", "originals", "case_conditions", "campaign_risk"}
    require(type(doc) is dict and required <= doc.keys() <= required | optional and
            doc["format"] == "scicert-source-decision-study-inputs/1" and
            not ("originals" in doc and "case_conditions" in doc), "DECISION_SOURCE_STUDY_MANIFEST")
    base = path.parent
    options = {k: decode(_original(base, doc[k])) for k in ("fit", "evaluation", "campaign_risk", "case_conditions") if k in doc}
    if "case_conditions" in options:
        _fields(options["case_conditions"], {"case_conditions"}, "DECISION_SOURCE_STUDY_MANIFEST")
        options["case_conditions"] = options["case_conditions"]["case_conditions"]
        require(type(options["case_conditions"]) is dict, "DECISION_SOURCE_STUDY_MANIFEST")
    if "campaign_risk" in options:
        require(type(options["campaign_risk"]) is dict, "DECISION_SOURCE_STUDY_MANIFEST")
    source = _original(base, doc["source"])
    modules = tuple(_materials(base, doc.get("modules", {})).values())
    if "originals" in doc:
        options["case_originals"] = _materials(base, doc["originals"])
    study = source_decision_study.prepare(source, doc["binding"], dependencies=modules, **options)
    return canonical(study)


def prepare_promotion(study, candidate):
    from ..campaign.decision_study import _declaration
    from ..campaign.promotion import _protocol

    template = _declaration(study)["evaluation"]
    protocol = canonical({**template, "candidate": candidate})
    _protocol(protocol)
    return protocol


def numerical_review(base, refs, *, read_original=_original):
    from .routed_interval_training import NumericalReviewOriginals

    _fields(refs, {"criterion", "adoption", "review", "attachments"}, "TRAINER_CLI_NUMERICAL_REVIEW")
    return NumericalReviewOriginals(*(read_original(base, refs[k]) for k in ("criterion", "adoption", "review")),
                                   _materials(base, refs["attachments"], read_original=read_original))


def _interval_admission(base, setup, lineage, current):
    from .training_admission import AdmissionCustody, AdmissionInputs, TrainingAdmission

    if not setup or "interval_records" not in setup:
        return None
    records = setup["interval_records"]
    require(type(records) is dict and records, "TRAINER_CLI_INTERVAL_RECORDS")
    custody = AdmissionCustody(lineage, current["trust"], current["now"], current["max_age"])
    checker = build_identity()

    def resolve(identifier):
        refs = records[identifier]
        keys = ("source", "request", "contract", "authority", "observation", "execution", "generation_manifest")
        _fields(refs, {*keys, "numerical_review"}, "TRAINER_CLI_INTERVAL_RECORD")
        return AdmissionInputs(**{k: _original(base, refs[k]) for k in keys}, checker_build=checker, custody=custody,
                               numerical_review=numerical_review(base, refs["numerical_review"]))

    return TrainingAdmission(resolve)


def _snapshot(base, doc):
    original = _document(_path(base, doc["trust_snapshot"]))
    require(type(original) is dict and {"as_of", "expires_at", "issuers"} <= set(original)
            <= {"as_of", "expires_at", "issuers", "withdrawn", "advisories"}, "TRAINER_CLI_TRUST")
    trust = TrustSnapshot(**original)
    now = int(time.time())
    age = doc["max_trust_age"]
    require(type(age) is int and age >= 0 and trust.fresh(now, age), "STALE_TRUST_SNAPSHOT")
    return {"trust": trust, "now": now, "max_age": age}


def _scientific(base, setup, lineage, current, *, read_original=_original):
    if setup is None:
        return None
    fields = {"owners", "profiles", "deprecations"}
    require(type(setup) is dict and set(setup) in (fields, fields | {"interval_records"}), "TRAINER_CLI_PROFILE_REGISTRY")
    require(type(setup["profiles"]) is list and type(setup["deprecations"]) is list,
            "TRAINER_CLI_PROFILE_REGISTRY")
    profiles = ProfileRegistry()
    for admission in setup["profiles"]:
        _fields(admission, {"manifest", "envelope", "attachments", "artifacts"}, "TRAINER_CLI_PROFILE_ADMISSION")
        profiles.admit(decode(read_original(base, admission["manifest"])), decode(read_original(base, admission["envelope"])),
                       _materials(base, admission["attachments"], read_original=read_original),
                       _materials(base, admission["artifacts"], read_original=read_original), **current)
    for change in setup["deprecations"]:
        _fields(change, {"profile", "successor", "reason", "recorded_at"}, "TRAINER_CLI_PROFILE_LIFECYCLE")
        profiles.deprecate(change["profile"], successor=change["successor"], reason=change["reason"],
                           recorded_at=change["recorded_at"])
    return ScientificTrainingProtocols(lineage, owners=setup["owners"], profiles=profiles)


def _check_operation(operation, action):
    fields = {"action", *_FIELDS[action]}
    if action == "promotion-certify-frame" and isinstance(operation, dict) and "rule" in operation:
        require(isinstance(operation["rule"], str), "DECISION_FRAME_PROOF_RULE")
        fields.add("rule")
    _fields(operation, fields, "TRAINER_CLI_OPERATION")
    require(operation["action"] == action, "TRAINER_CLI_ACTION")


def load_host(host_path, store_path, action):
    """Resolve command and store exclusively from the independently supplied host manifest."""
    path = host_path.resolve(strict=True)
    base = path.parent
    host = _document(path)
    _fields(host, {"format", "checker_build", "store", "trust_snapshot", "max_trust_age", "scientific", "operation"} |
            ({"shared_risk"} if type(host) is dict and "shared_risk" in host else set()),
            "TRAINER_CLI_HOST")
    require(host["format"] == HOST and host["checker_build"] == build_identity(), "TRAINER_CLI_CHECKER")
    database = _path(base, host["store"])
    require(database.samefile(store_path), "TRAINER_CLI_STORE")
    operation = host["operation"]
    _check_operation(operation, action)
    current = _snapshot(base, host)
    registry = _shared_registry(base, database, host.get("shared_risk"), action)
    return base, database, operation, host["scientific"], current, registry


def execute(host, store, *, frame_installation=None):
    base, database, op, scientific, current, registry = host
    action = op["action"]
    _check_operation(op, action)
    if action == "risk-registry-init":
        return {"registry": registry.identity}
    if action == "risk-family-register":
        return registry.register(_original(base, op["family"]), decode(_original(base, op["envelope"])),
                                 _materials(base, op["attachments"]), **current)
    if action == "risk-family-audit":
        _digest(op["family"])
        return registry.audit(op["family"], **current)
    lineage = TrainingLineage(database)
    if action == "decision-study-adopt":
        from ..campaign import decision_study
        gate = CheckpointPromotionGate(store, confirmation_lineage=lineage, shared_risk=registry)
        return decision_study.adopt(gate, _original(base, op["study"]), decode(_original(base, op["envelope"])),
                                    _materials(base, op["attachments"]), **current)
    if action == "decision-dataset-admit":
        from ..campaign import decision_dataset
        return decision_dataset.admit(store, lineage, _original(base, op["dataset"]),
            envelope=decode(_original(base, op["envelope"])), attachments=_materials(base, op["attachments"]),
            originals=_materials(base, op["originals"]), **current)
    records = {"holdout-register": lineage.register_holdout, "exposure-record": lineage.record_exposure,
               "feedback-record": lineage.record_feedback}
    if action in records:
        return records[action](decode(_original(base, op["declaration"])), decode(_original(base, op["envelope"])),
                               _materials(base, op["attachments"]), **current)
    if action == "study-adopt":
        protocols = _scientific(base, scientific, lineage, current)
        require(protocols is not None, "TRAINER_CLI_SCIENTIFIC_REQUIRED")
        require(type(op["decisions"]) is dict and set(op["decisions"]) <= set(ROLES), "SCIENTIFIC_PROTOCOL_INPUT")
        decisions = {role: decode(_original(base, ref)) for role, ref in op["decisions"].items()}
        return protocols.adopt(_original(base, op["protocol"]), decisions=decisions,
                               attachments=_materials(base, op["attachments"]), **current)
    if action.startswith("promotion-"):
        needs_study = action in ("promotion-adopt", "promotion-decide") or (
            action == "promotion-score" and type(scientific) is dict and "interval_records" in scientific)
        protocols = _scientific(base, scientific, lineage, current) if needs_study else None
        admission = _interval_admission(base, scientific, lineage, current) if needs_study else None
        gate = CheckpointPromotionGate(store, confirmation_lineage=lineage, scientific_protocols=protocols,
                                       interval_admission=admission, shared_risk=registry)
        if action == "promotion-current":
            return gate.current(op["campaign"], **current)
        if action == "promotion-certify-frame":
            return gate.certify_frame(op["protocol"], installation=frame_installation, rule=op.get("rule"), **current)
        if action == "promotion-score":
            return gate.score(op["protocol"], originals=_materials(base, op["originals"]), exposures=op["exposures"],
                              uncertainty_losses=op["uncertainty_losses"], frame_installation=frame_installation, **current)
        attachments = _materials(base, op["attachments"])
        if action == "promotion-decide":
            return gate.decide(_original(base, op["report"]), decode(_original(base, op["evaluator_envelope"])),
                               decode(_original(base, op["reviewer_envelope"])), attachments, action=op["review_action"],
                               frame_installation=frame_installation, **current)
        envelope = decode(_original(base, op["envelope"]))
        if action == "promotion-witness-draw":
            return gate.witness_draw(op["protocol"], envelope, attachments, **current)
        if action == "promotion-rollback":
            return gate.rollback(_original(base, op["request"]), envelope, attachments, **current)
        return gate.adopt(_original(base, op["protocol"]), envelope, attachments, **current)
    protocols = _scientific(base, scientific, lineage, current)
    runner = TrainerUpdates(store, confirmation_lineage=lineage, scientific_protocols=protocols, shared_risk=registry,
                            interval_admission=_interval_admission(base, scientific, lineage, current))
    if action == "trainer-fit-decisions":
        return runner.fit_decisions(op["attempt"], pre_checkpoint=_original(base, op["pre_checkpoint"]), **current)
    if action == "trainer-begin":
        attempt = runner.begin(_original(base, op["request"]), pre_checkpoint=_original(base, op["pre_checkpoint"]),
                               artifacts=_materials(base, op["artifacts"]), **current)
        return {"attempt": attempt, "status": "RESERVED"}
    if action == "trainer-finish":
        post = op["post_checkpoint"]
        return runner.finish(_original(base, op["receipt"]), pre_checkpoint=_original(base, op["pre_checkpoint"]),
                             post_checkpoint=None if post is None else _original(base, post),
                             trace=_original(base, op["trace"]), envelope=decode(_original(base, op["envelope"])),
                             attachments=_materials(base, op["attachments"]), **current)
    checkpoints = _materials(base, op["checkpoints"])
    if action == "trainer-audit":
        return runner.audit(op["campaign"], checkpoints=checkpoints, **current)
    if action == "trainer-transfer":
        require(type(op["ablations"]) is dict, "TRAINER_TRANSFER_ABLATIONS")
        ablations = {attempt: _original(base, ref) for attempt, ref in op["ablations"].items()}
        return runner.assess_transfer(op["campaign"], checkpoints=checkpoints, ablations=ablations, **current)
    ablation = op["ablation"]
    return runner.assess(op["attempt"], op["promotion_protocol"], checkpoints=checkpoints,
                         ablation=None if ablation is None else _original(base, ablation), **current)
