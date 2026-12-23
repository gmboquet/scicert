"""Audit a selected training release against an isolated SciCert installation."""

from hashlib import file_digest
from io import BytesIO
from pathlib import Path
import re
import sys

from .. import installed_originals
from ..core.budget import Budget, Limits
from ..core.codec import canonical, decode, raw_digest
from ..core.errors import require
from ..core.lean_cli import selected_lean
from ..evidence.host_originals import HostOriginals
from ..evidence.rsi_acceptance import _datasets, _selection
from ..evidence.rsi_acceptance_host import APPROVAL_LIMITS, open_rsi_stage_inputs
from .training_import import export_training_records
from .trust_snapshot import read_trust_snapshot


SELECTION = "scicert-installed-training-selection/1"
REPORT = "scicert-installed-training-audit/1"
LIMITS = Limits(bytes=16_384, depth=8, nodes=128, string_chars=1024)
_DIGEST = re.compile(r"sha256:[0-9a-f]{64}")
_IDENTITIES = {"python_sha256", "dataset", "dataset_export"}
_ORIGINALS = {"wheel", "approval", "trust_snapshot"}


def _open_selection(path, expected_sha256):
    with path.open("rb") as stream:
        raw = stream.read(LIMITS.bytes + 1)
    require(0 < len(raw) <= LIMITS.bytes and raw_digest(raw) == expected_sha256,
            "INSTALLED_TRAINING_SELECTION_DIGEST")
    selected = decode(raw, LIMITS)
    require(type(selected) is dict and selected.keys() == {"format", "max_trust_age", "originals", *_IDENTITIES}
            and selected["format"] == SELECTION, "INSTALLED_TRAINING_SELECTION")
    require(all(type(selected[key]) is str and _DIGEST.fullmatch(selected[key]) for key in _IDENTITIES)
            and type(selected["max_trust_age"]) is int and selected["max_trust_age"] >= 0, "INSTALLED_TRAINING_SELECTION")
    require(type(selected["originals"]) is dict and selected["originals"].keys() == _ORIGINALS,
            "INSTALLED_TRAINING_ORIGINALS")
    return selected


def _python_digest():
    with Path(sys.executable).open("rb") as stream:
        return "sha256:" + file_digest(stream, "sha256").hexdigest()


def _review_release(host, subject, dataset, export, *, trust, now, max_age):
    unavailable = trust.withdrawn | trust.advisories
    store = host.updates.store
    checkpoint = subject["checkpoint"]
    state = store.current_training_use("checkpoint", checkpoint, withdrawn=unavailable)
    manifest = state["manifest"]
    weights = host.checkpoints.get(checkpoint)
    require(state["usable"] and weights is not None and raw_digest(weights) == checkpoint
            and manifest.get("checkpoint") == checkpoint and manifest.get("byte_length") == len(weights),
            "INSTALLED_TRAINING_CHECKPOINT")
    datasets = manifest.get("datasets", [])
    exports = manifest.get("dataset_exports", [])
    require(type(datasets) is list and type(exports) is list and len(datasets) == len(exports)
            and (dataset, export) in zip(datasets, exports), "INSTALLED_TRAINING_CHECKPOINT_EXPORT")

    state = store.current_training_use("dataset-export", export, withdrawn=unavailable)
    retained = state["manifest"]
    require(state["usable"] and raw_digest(canonical(retained)) == export
            and retained.get("format") == "scicert-training-dataset-export/1" and retained.get("dataset") == dataset
            and retained.get("qualification_status") == "NOT_QUALIFIED", "INSTALLED_TRAINING_DATASET_EXPORT")
    datasets, members = _datasets(host, subject, [dataset], trust.withdrawn, now, max_age,
                                  advisories=trust.advisories)
    batch = export_training_records(decode(raw) for raw in members.values())
    retained_rows = retained.get("records")
    require(retained.get("batch_digest") == batch["batch_digest"] and type(retained_rows) is list
            and len(retained_rows) == len(batch["records"]), "INSTALLED_TRAINING_DATASET_ORDER")
    for bound, record in zip(retained_rows, batch["records"]):
        require(type(bound) is dict and bound.get("record_digest") == record["record_digest"]
                and bound.get("exposure") == record["exposure"]["exposure_id"]
                and bound.get("generation") == record["generation"]["generation_id"],
                "INSTALLED_TRAINING_DATASET_ORDER")
    export_trust = retained.get("trust_snapshot")
    require(type(export_trust) is str and _DIGEST.fullmatch(export_trust)
            and export_trust not in unavailable, "INSTALLED_TRAINING_EXPORT_TRUST")
    return {
        "checkpoint": checkpoint, "dataset": dataset, "dataset_export": export,
        "batch_digest": batch["batch_digest"], "export_trust_snapshot": export_trust,
        "generation": subject["generation"], "admitted_rows": datasets[dataset],
    }


def audit_training_release(
    selection_path, selection_sha256, *, now, open_backend,
    expected_candidate=None, expected_trust=None, trust_max_age=None,
):
    """Replay one selected training audit inside the independently selected installed wheel."""
    selected = _open_selection(selection_path, selection_sha256)
    root = installed_originals._installed_root()
    require(_python_digest() == selected["python_sha256"], "INSTALLED_TRAINING_INTERPRETER")
    folder = selection_path.resolve(strict=True).parent
    originals = HostOriginals(folder, diagnostic_prefix="INSTALLED_TRAINING")
    refs = selected["originals"]
    trust_raw = originals.read(refs["trust_snapshot"])
    trust = read_trust_snapshot(BytesIO(trust_raw), error_code="INSTALLED_TRAINING_TRUST")
    if expected_trust is not None:
        require(trust.identity() == expected_trust.identity(), "INSTALLED_TRAINING_PROJECT_TRUST")
    max_age = selected["max_trust_age"]
    if trust_max_age is not None:
        max_age = min(max_age, trust_max_age)
    require(trust.fresh(now, max_age), "STALE_TRUST_SNAPSHOT")
    unavailable = trust.withdrawn | trust.advisories
    wheel = originals.read(refs["wheel"], limit=installed_originals.MAX_EXPANDED_BYTES)
    approval_path = originals._path(refs["approval"])
    approval = originals.read(refs["approval"], limit=APPROVAL_LIMITS.bytes)
    pins = {role: refs[role]["sha256"] for role in _ORIGINALS}
    expected, checker, registry = installed_originals.wheel_package(wheel, Budget())
    candidate = {"source_digest": checker, "build_digest": checker, "registry_digest": registry}
    require(expected_candidate is None or candidate == expected_candidate, "INSTALLED_TRAINING_PROJECT_CANDIDATE")
    require(unavailable.isdisjoint({selection_sha256, checker, registry, *pins.values(),
                                    *(selected[key] for key in _IDENTITIES)}), "INSTALLED_TRAINING_WITHDRAWN")
    files = installed_originals._installed_files(root, expected, Budget())
    installed_originals._loaded_project_imports(root, files, sys.modules)

    backend = open_backend()
    with open_rsi_stage_inputs(
        approval_path.parent, approval, pins["approval"],
        candidate=candidate, trust=trust, now=now, max_age=max_age, backend=backend,
        unavailable=unavailable,
    ) as host:
        subject = _selection(host, candidate, unavailable)
        review = _review_release(host, subject, selected["dataset"], selected["dataset_export"],
                                 trust=trust, now=now, max_age=max_age)
        subject_sha256 = host.adopted_digest

    files = installed_originals._installed_files(root, expected, Budget())
    imports = installed_originals._loaded_project_imports(root, files, sys.modules)
    require(_python_digest() == selected["python_sha256"], "INSTALLED_TRAINING_INTERPRETER")
    return {
        "format": REPORT, "selection_sha256": selection_sha256, "candidate": candidate,
        "originals": pins, "python_sha256": selected["python_sha256"], "installed_imports": imports,
        "trust_snapshot": trust.identity(), "subject_sha256": subject_sha256,
        "proof_environment_sha256": backend.proof_environment.identity if backend is not None else None,
        "reviewed_at": now, "result": review,
        "qualification_status": "NOT_QUALIFIED",
    }


def audit_selected(args, *, now):
    return audit_training_release(
        args.selection, args.selection_sha256, now=now, open_backend=lambda: selected_lean(args),
    )
