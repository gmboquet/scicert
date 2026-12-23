"""Resolve an independently pinned host selection for empirical reward settlement."""

from dataclasses import dataclass
from io import BytesIO
from pathlib import Path
from time import time

from ..campaign.lineage import TrainingLineage
from ..core.codec import decode
from ..core.errors import require
from ..core.registry_persistence import PersistentUnifiedAdmissionRegistry
from ..evidence.geolean_handoff_common import LIMITS, MAX_ORIGINAL_BYTES, MAX_TOTAL_BYTES, fields
from ..evidence.host_originals import HostOriginals, WithheldHostOriginals
from ..evidence.scientific_chain_local_replay import EmpiricalScientificChainGeoLeanInstallation, ScientificChainGeoLeanInstallation
from ..evidence.scientific_chain_publication import MANIFEST
from ..evidence.workload_measurement import _digest
from .empirical_generation_member import EmpiricalProofReplaySelection
from .trust_snapshot import TrustSnapshot, read_trust_snapshot


FORMAT = "scicert-empirical-reward-settlement-host/1"
_CODE = "EMPIRICAL_REWARD_HOST"
_ORIGINAL_ROLES = ("member_sha256", "adjudication_sha256", "trust_sha256")
_LOCAL_FIELDS = ("executable", "executable_sha256", "checker_sha256", "registry_sha256", "bundle", "artifacts", "seconds")
_PROOF_SELECTION = "empirical_proof_return_sha256"
_FULL_REPLAY = "empirical_geolean"
_RESOURCE_SELECTION = "empirical_resource_selection_sha256"
_DECISION_SELECTION = "empirical_decision_selection_sha256"


def _path(folder, name, *, exists=True):
    require(type(name) is str and bool(name) and "\x00" not in name and not Path(name).is_absolute()
            and ".." not in Path(name).parts, _CODE + "_PATH")
    path = (folder / name).resolve(strict=exists)
    require(path != folder and path.is_relative_to(folder), _CODE + "_PATH")
    return path


def _local_paths(folder, selection, *, inputs, public_file):
    require(all(_digest(selection[role]) for role in ("executable_sha256", "checker_sha256", "registry_sha256"))
            and type(selection["seconds"]) is int and 0 < selection["seconds"] <= 3600, _CODE + "_VERIFIER")
    runner, bundle = (_path(folder, selection[role]) for role in ("executable", "bundle"))
    artifacts = _path(folder, selection["artifacts"], exists=False)
    require(bundle.is_dir() and runner.is_file(), _CODE + "_PATH")
    public_file(runner)
    require(all(not artifacts.is_relative_to(source) and not source.is_relative_to(artifacts)
                for source in (*inputs, runner, bundle)), _CODE + "_ARTIFACTS")
    return runner, bundle, artifacts


@dataclass(frozen=True)
class ProjectEmpiricalReview:
    lineage_sha256: str
    snapshot_path: Path
    trust: TrustSnapshot
    now: int
    max_age: int


def _open_selected(path, expected_sha256, *, read_only=False, project_review=None):
    """Reopen the selected inputs with the ledger access required by their consumer."""
    require(project_review is None or (read_only and type(project_review) is ProjectEmpiricalReview),
            _CODE + "_PROJECT_REVIEW")
    path = Path(path).absolute()
    folder = path.parent.resolve(strict=True)
    raw = HostOriginals(folder, diagnostic_prefix=_CODE).read({"path": path.name, "sha256": expected_sha256},
                                                             limit=LIMITS.bytes)
    document = decode(raw, LIMITS)
    required = {
        "format", *_ORIGINAL_ROLES, "originals_directory", "originals", "protected_sha256s", "max_trust_age",
        "publication", "lineage_store", "evaluator_registry", "local_geolean",
    }
    optional = {_PROOF_SELECTION, _FULL_REPLAY, _RESOURCE_SELECTION, _DECISION_SELECTION}
    require(type(document) is dict and required <= document.keys() <= required | optional,
            _CODE + "_SELECTION")
    pins = [document[role] for role in _ORIGINAL_ROLES]
    if _PROOF_SELECTION in document:
        pins.append(document[_PROOF_SELECTION])
    full = None
    if _FULL_REPLAY in document:
        require(_PROOF_SELECTION in document, _CODE + "_EMPIRICAL_SELECTION")
        full = fields(document[_FULL_REPLAY], (*_LOCAL_FIELDS, "proposition_approval_sha256"), _CODE + "_EMPIRICAL_SELECTION")
        pins.append(full["proposition_approval_sha256"])
    if _RESOURCE_SELECTION in document:
        require((not read_only or project_review is not None) and full is not None,
                _CODE + "_EMPIRICAL_RESOURCE_SELECTION")
        pins.append(document[_RESOURCE_SELECTION])
    if _DECISION_SELECTION in document:
        require(_RESOURCE_SELECTION in document, _CODE + "_EMPIRICAL_DECISION_SELECTION")
        pins.append(document[_DECISION_SELECTION])
    require(document["format"] == FORMAT and all(map(_digest, pins)) and len(set(pins)) == len(pins)
            and expected_sha256 not in pins, _CODE + "_SELECTION")
    max_age = document["max_trust_age"]
    require(type(max_age) is int and 0 <= max_age < 2**63, _CODE + "_TRUST")
    root = _path(folder, document["originals_directory"])
    require(root.is_dir(), _CODE + "_ORIGINALS")
    protected = document["protected_sha256s"]
    require(type(protected) is list and 0 < len(protected) <= 32 and all(map(_digest, protected))
            and set(protected).isdisjoint({*pins, expected_sha256}), _CODE + "_PROTECTED")
    originals = WithheldHostOriginals(
        root, document["originals"], protected, withheld_digests=protected, diagnostic_prefix=_CODE,
        max_originals=16_384, per_file_limit=MAX_ORIGINAL_BYTES, total_limit=MAX_TOTAL_BYTES,
    )
    require(all(pin in originals for pin in pins), _CODE + "_ORIGINALS")
    trust_raw = originals.read(document["trust_sha256"], limit=LIMITS.bytes)
    trust = read_trust_snapshot(BytesIO(trust_raw), error_code=_CODE + "_TRUST")
    now = int(time()) if project_review is None else project_review.now
    if project_review is not None:
        require(trust.identity() == project_review.trust.identity()
                and _digest(project_review.lineage_sha256)
                and project_review.lineage_sha256 not in set(protected) | set(pins) | {expected_sha256}
                and project_review.lineage_sha256 not in trust.withdrawn | trust.advisories,
                _CODE + "_PROJECT_REVIEW")
        max_age = min(max_age, project_review.max_age)
    TrainingLineage._fresh(trust, now, max_age)
    require((trust.withdrawn | trust.advisories).isdisjoint({expected_sha256, *pins}), _CODE + "_RESTRICTED")

    publication = _path(folder, document["publication"])
    ledger_path = _path(folder, document["lineage_store"])
    require(ledger_path.is_file() and publication.is_file() and publication.name == MANIFEST, _CODE + "_PATH")
    protected_files = [root / document["originals"][pin]["path"] for pin in protected]

    def public_file(selected):
        require(not any(candidate.exists() and candidate.samefile(selected) for candidate in protected_files),
                _CODE + "_WITHHELD_ALIAS")

    for selected in (path, publication, ledger_path):
        public_file(selected)
    local = fields(document["local_geolean"], _LOCAL_FIELDS, _CODE + "_VERIFIER")
    inputs = (path, root, publication.parent, ledger_path)
    runner, bundle, artifacts = _local_paths(folder, local, inputs=inputs, public_file=public_file)
    require(all(not ledger_path.is_relative_to(source) for source in (root, publication.parent, bundle)),
            _CODE + "_LINEAGE_PATH")
    replay = None
    if full is not None:
        full_runner, full_bundle, full_artifacts = _local_paths(folder, full, inputs=(*inputs, runner, bundle),
                                                               public_file=public_file)
        require(not ledger_path.is_relative_to(full_bundle)
                and not artifacts.is_relative_to(full_bundle) and not full_bundle.is_relative_to(artifacts)
                and not full_runner.is_relative_to(artifacts), _CODE + "_EMPIRICAL_PATH")
        replay = EmpiricalProofReplaySelection(EmpiricalScientificChainGeoLeanInstallation(
            full_runner, full["executable_sha256"], full["checker_sha256"], full["registry_sha256"], full_bundle,
            seconds=full["seconds"],
        ), full["proposition_approval_sha256"], full_artifacts)
    registry = None
    if document["evaluator_registry"] is not None:
        approved = fields(document["evaluator_registry"], ("path", "store", "head"), _CODE + "_REGISTRY")
        require(all(_digest(approved[role]) for role in ("store", "head")), _CODE + "_REGISTRY")
        registry_path = _path(folder, approved["path"])
        public_file(registry_path)
        require(registry_path.is_file() and not registry_path.samefile(ledger_path)
                and not registry_path.is_relative_to(artifacts)
                and (replay is None or not registry_path.is_relative_to(replay.artifacts)), _CODE + "_REGISTRY")
        registry = PersistentUnifiedAdmissionRegistry(registry_path, store=approved["store"],
                                                       expected_head=approved["head"], trust=trust, now=now,
                                                       max_age=max_age, read_only=read_only)
    verifier = ScientificChainGeoLeanInstallation(
        runner, local["executable_sha256"], local["checker_sha256"], local["registry_sha256"], bundle, artifacts,
        seconds=local["seconds"],
    )
    member, adjudication = (originals.read(pin, limit=LIMITS.bytes) for pin in pins[:2])
    if project_review is not None:
        ledger_path = HostOriginals(folder, diagnostic_prefix=_CODE).database(
            {"path": document["lineage_store"], "sha256": project_review.lineage_sha256},
            project_review.snapshot_path,
        )
    ledger = TrainingLineage(ledger_path, read_only=read_only, evaluator_registry=registry)
    return ledger, member, dict(
        adopted_selection_sha256=document["member_sha256"], adjudication=adjudication,
        adopted_adjudication_sha256=document["adjudication_sha256"], originals=originals,
        protected_originals=frozenset(protected), publication_path=publication, trust_raw=trust_raw,
        trust_sha256=document["trust_sha256"], max_age=max_age, local_verifier=verifier,
        empirical_proof_return_sha256=document.get(_PROOF_SELECTION), empirical_proof_replay=replay,
        empirical_resource_selection_sha256=document.get(_RESOURCE_SELECTION),
        empirical_decision_selection_sha256=document.get(_DECISION_SELECTION),
    )


def settle_selected(path, expected_sha256):
    """Open only selected host inputs and send the exact originals to the ledger."""
    ledger, member, context = _open_selected(path, expected_sha256)
    return ledger.settle_empirical_reward(member, **context)
