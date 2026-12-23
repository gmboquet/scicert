"""Strict training-record import and durable release operations with host custody."""
from __future__ import annotations

import argparse
from contextlib import closing, nullcontext
import json
from pathlib import Path
import re
import shlex
import sqlite3
import sys
import time

from scicert.campaign.lineage import TrainingLineage
from scicert.core.budget import Limits
from scicert.core.codec import canonical, decode, raw_digest
from scicert.core.errors import VerificationError, require
from scicert.core.store import ContentStore, StoredAttachments
from scicert.core.lean_cli import add_lean_options, selected_lean
from scicert.language.v1.ast import LanguageError, export
from .training_admission import AdmissionCustody, AdmissionInputs, TrainingAdmission
from .training_import import DurableNoUpdateDatasetLoader, NoUpdateTrainer, SQLiteTrainingStore
from .trust_snapshot import TrustSnapshot
from . import trainer_cli


HOST_FORMAT = "scicert-training-cli-host/1"
MATERIAL = {"source", "request", "contract", "authority", "observation", "execution", "generation_manifest"}


def _bytes(path):
    with path.open("rb") as stream:
        raw = stream.read(Limits().bytes + 1)
    require(len(raw) <= Limits().bytes, "BYTE_LIMIT")
    return raw


def _path(base, name):
    require(type(name) is str and bool(name) and not Path(name).is_absolute(), "TRAINING_HOST_PATH")
    return (base / name).resolve(strict=True)


def _original(base, reference):
    require(type(reference) is dict and set(reference) == {"path", "sha256"}, "TRAINING_HOST_ORIGINAL")
    raw = _bytes(_path(base, reference["path"]))
    require(raw_digest(raw) == reference["sha256"], "TRAINING_HOST_ORIGINAL_DIGEST")
    return raw


def _host(path, *, native_backend=None, pin_trust=False):
    path = path.resolve(strict=True)
    doc = decode(_bytes(path))
    require(type(doc) is dict and set(doc) == {
        "format", "checker_build", "trust_snapshot", "max_trust_age", "lineage_store", "records",
    } and doc["format"] == HOST_FORMAT, "TRAINING_HOST_MANIFEST")
    require(type(doc["checker_build"]) is str and re.fullmatch("sha256:[0-9a-f]{64}", doc["checker_build"]),
            "TRAINING_HOST_CHECKER_PIN")
    require(type(doc["max_trust_age"]) is int and doc["max_trust_age"] >= 0, "TRAINING_HOST_TRUST_AGE")
    require(type(doc["records"]) is dict, "TRAINING_HOST_RECORDS")
    for item in doc["records"].values():
        require(type(item) is dict and set(item) in (MATERIAL, MATERIAL | {"measurement_origin"}, MATERIAL | {"acquisition_store"},
                                                     MATERIAL | {"numerical_review"}),
                "TRAINING_HOST_RECORD_MATERIAL")
    base = path.parent
    ledger_path = _path(base, doc["lineage_store"])
    require(ledger_path.is_file(), "TRAINING_HOST_LINEAGE")
    ledger = TrainingLineage(ledger_path)

    def current_custody():
        # The host selects this location independently. Read the current snapshot
        # again on each resolution, including withdrawals since the last import.
        snapshot = decode(_bytes(_path(base, doc["trust_snapshot"])))
        require(type(snapshot) is dict and {"as_of", "expires_at", "issuers"} <= set(snapshot)
                <= {"as_of", "expires_at", "issuers", "withdrawn", "advisories"}, "TRAINING_HOST_TRUST")
        trust = TrustSnapshot(**snapshot)
        now = int(time.time())
        require(trust.fresh(now, doc["max_trust_age"]), "STALE_TRUST_SNAPSHOT")
        return AdmissionCustody(ledger, trust, now, doc["max_trust_age"])

    selected = current_custody()

    def resolve(identifier):
        entry = doc["records"][identifier]
        # Dataset export binds every fresh admission to one snapshot and time.
        custody = selected if pin_trust else current_custody()
        material = {role: _original(base, reference) for role, reference in entry.items()
                    if role not in ("acquisition_store", "numerical_review")}
        if "numerical_review" in entry:
            material["numerical_review"] = trainer_cli.numerical_review(base, entry["numerical_review"])
        if "acquisition_store" in entry:
            directory = _path(base, entry["acquisition_store"])
            require(directory.is_dir(), "TRAINING_HOST_ACQUISITION_STORE")
            material["acquisition_attachments"] = StoredAttachments(ContentStore(directory))
        if native_backend is not None and "numerical_review" not in entry:
            material["native_backend"] = native_backend
        return AdmissionInputs(**material, checker_build=doc["checker_build"], custody=custody)

    return TrainingAdmission(resolve), selected


def _parser():
    p = argparse.ArgumentParser(prog="scicert training", description=__doc__)
    sub = p.add_subparsers(dest="action", required=True)
    for action, help_text in {
        "import": "Reverify and import original rows in no-update mode",
        "release": "Register an ordered release of admitted records",
        "read": "Recheck the independent originals and read a released dataset",
        "dataset-export": "Export the exact ordered dataset under one current host trust snapshot",
        "checkpoint": "Register checkpoint bytes and their training ancestry",
        "withdraw": "Withdraw an identity from future use and find its descendants",
        "status": "Inspect recorded ancestry and current local withdrawals",
    }.items():
        cmd = sub.add_parser(action, help=help_text)
        cmd.add_argument("--store", required=True, type=Path, help="SQLite training store")
        if action in {"import", "read", "dataset-export"}:
            cmd.add_argument("--admission", required=True, type=Path, help="Independent host material manifest")
            add_lean_options(cmd)
        if action in {"release", "status", "checkpoint"}:
            cmd.add_argument("--admission", type=Path, help="Consult current host withdrawals and advisories")
        if action == "import":
            cmd.add_argument("batch", type=Path)
            cmd.add_argument("--weights", required=True, help="Comma-separated exact rational no-update weights")
            cmd.add_argument("--bias", required=True, help="Exact rational no-update bias")
            cmd.add_argument("--output-chart", type=Path, help="Host JSON chart for the predictor's quantity output")
        elif action == "release":
            cmd.add_argument("--record", action="append", required=True, help="Ordered record digest, repeatable")
        elif action in {"read", "dataset-export"}:
            cmd.add_argument("identity", help="Dataset digest")
        elif action == "checkpoint":
            cmd.add_argument("checkpoint", type=Path, help="Original checkpoint bytes")
            cmd.add_argument("--dataset", action="append", default=[])
            cmd.add_argument("--dataset-export", action="append", default=[],
                             help="Ordered export digest for each --dataset. Requires --admission.")
            cmd.add_argument("--parent", action="append", default=[])
            cmd.add_argument("--baseline", action="store_true")
        else:
            cmd.add_argument("kind", choices=["record", "dataset", "dataset-export", "checkpoint"]
                             if action == "status" else None)
            cmd.add_argument("identity")
            if action == "withdraw":
                cmd.add_argument("--reason", required=True)
    audit = sub.add_parser("audit-installed-release", help="Audit a pinned fit export and checkpoint from an isolated install")
    audit.add_argument("--selection", required=True, type=Path, help="Independent installed training selection")
    audit.add_argument("--selection-sha256", required=True, help="Independently selected digest of the selection bytes")
    add_lean_options(audit)
    boundary = sub.add_parser("review-evaluator", help="Reproduce boundary controls before trusted training")
    boundary.add_argument("--selection", required=True, type=Path, help="Independent fit and evaluator review selection")
    boundary.add_argument("--selection-sha256", required=True, help="Independently selected digest of the selection bytes")
    boundary.add_argument("--output", type=Path, help="Write the canonical review evidence to a new file")
    settle = sub.add_parser("settle-empirical-reward", help="Adjudicate pinned held-out originals and settle the event")
    settle.add_argument("--selection", required=True, type=Path, help="Independent host selection of settlement originals")
    settle.add_argument("--selection-sha256", required=True, help="Independently selected SHA-256 of that document")
    frame = sub.add_parser("decision-frame-conditions", help="Prepare task commitments on the custodian's host")
    frame.add_argument("--manifest", required=True, type=Path, help="Local manifest with pinned protocol and case originals")
    prepare = sub.add_parser("decision-study-prepare", help="Build a signable study from SciCert source and custody files")
    prepare.add_argument("--manifest", required=True, type=Path, help="Pinned source, fit, evaluation and optional originals")
    prepare.add_argument("--output", required=True, type=Path, help="Write the canonical study to this new file")
    protocol = sub.add_parser("decision-study-protocol", help="Prepare the frozen evaluation for a fitted candidate")
    protocol.add_argument("--study", required=True, type=Path, help="Original prospective study file")
    protocol.add_argument("--candidate", required=True, help="Fitted checkpoint digest")
    protocol.add_argument("--output", required=True, type=Path, help="Write the canonical promotion protocol to this new file")
    for action, description in trainer_cli.ACTIONS.items():
        parser = sub.add_parser(action, help=description, description=description)
        if action in ("promotion-score", "promotion-decide", "promotion-certify-frame"):
            add_lean_options(parser)
        parser.add_argument("--store", required=True, type=Path, help="Existing host training SQLite store")
        parser.add_argument("--host", required=True, type=Path,
                            help="Independent scicert-trainer-cli-host/1 manifest with pinned operation originals")
    return p


def main(argv=None):
    argv = list(sys.argv[1:] if argv is None else argv)
    opts = _parser().parse_args(argv)
    try:
        if opts.action == "audit-installed-release":
            from .installed_training import audit_selected

            result = audit_selected(opts, now=int(time.time()))
            sys.stdout.write(json.dumps(result, sort_keys=True) + "\n")
            return 0
        if opts.action == "review-evaluator":
            from scicert.evidence.pretraining_review import review_selected
            from scicert.language.v1.cli import write_bytes_new

            result = review_selected(opts.selection, opts.selection_sha256, now=int(time.time()))
            if opts.output is not None:
                write_bytes_new(opts.output, canonical(result))
            sys.stdout.write(json.dumps(result, sort_keys=True) + "\n")
            return 0 if result["status"] == "REVIEWED_SCOPED" else 3
        if opts.action == "settle-empirical-reward":
            from .empirical_settlement_cli import settle_selected

            result = settle_selected(opts.selection, opts.selection_sha256)
            sys.stdout.write(json.dumps(result, sort_keys=True) + "\n")
            return 2 if result["status"] == "REFUSED" else 0
        if opts.action in ("decision-study-prepare", "decision-study-protocol"):
            from scicert.language.v1.cli import write_bytes_new
            if opts.action == "decision-study-prepare":
                raw = trainer_cli.prepare_source_study(opts.manifest)
                field = "study"
            else:
                raw = trainer_cli.prepare_promotion(_bytes(opts.study), opts.candidate)
                field = "protocol"
            write_bytes_new(opts.output, raw)
            sys.stdout.write(json.dumps({field: raw_digest(raw)}, sort_keys=True) + "\n")
            return 0
        if opts.action == "decision-frame-conditions":
            result = trainer_cli.frame_conditions(opts.manifest)
            sys.stdout.write(json.dumps(result, sort_keys=True) + "\n")
            return 0
        if opts.action == "checkpoint" and opts.dataset_export:
            require(opts.admission is not None, "TRAINING_EXPORT_HOST_REQUIRED")
        admission = custody = None
        unavailable = ()
        if getattr(opts, "admission", None):
            admission, custody = _host(opts.admission, native_backend=selected_lean(opts),
                                       pin_trust=opts.action == "dataset-export")
            unavailable = custody.trust.withdrawn | custody.trust.advisories
        if opts.action != "import" and not opts.store.is_file():
            raise VerificationError("TRAINING_STORE_NOT_FOUND")
        trainer_host = (trainer_cli.load_host(opts.host, opts.store, opts.action)
                        if opts.action in trainer_cli.ACTIONS else None)
        with (nullcontext(None) if opts.action in trainer_cli.REGISTRY_ACTIONS else closing(SQLiteTrainingStore(opts.store))) as store:
            success = True
            if trainer_host is not None:
                result = trainer_cli.execute(trainer_host, store, frame_installation=selected_lean(opts))
                if opts.action == "study-adopt":
                    success = result["status"] == "ADOPTED"
            elif opts.action == "import":
                chart = decode(_bytes(opts.output_chart)) if opts.output_chart is not None else None
                trainer = NoUpdateTrainer(mode="no-update", weights=opts.weights.split(","), bias=opts.bias,
                                          output_chart=chart)
                loader = DurableNoUpdateDatasetLoader(trainer, command=shlex.join(["scicert", "training", *argv]),
                                                      store=store, admission=admission)
                result = loader.consume(decode(_bytes(opts.batch)), withdrawn_sources=tuple(unavailable),
                                        withdrawn_generations=tuple(unavailable))
                success = all(r["classification"] in {"accepted", "duplicate"}
                              and r.get("admission_digest")
                              and set(r["consumer_refusal_reasons"]) <= {"EXACT_REPLAY_NO_DOUBLE_CREDIT"}
                              for r in result["output"]["rows"])
            elif opts.action == "release":
                result = {"dataset": store.register_dataset(opts.record, withdrawn=unavailable)}
            elif opts.action == "read":
                result = store.read_dataset(opts.identity, admission=admission, withdrawn=unavailable)
            elif opts.action == "dataset-export":
                result = store.export_dataset(
                    opts.identity, admission=admission, trust=custody.trust, now=custody.now, max_age=custody.max_age,
                )
            elif opts.action == "checkpoint":
                result = {"checkpoint": store.register_checkpoint_file(
                    opts.checkpoint, datasets=opts.dataset, parents=opts.parent, baseline=opts.baseline,
                    withdrawn=unavailable, dataset_exports=opts.dataset_export,
                )}
            elif opts.action == "withdraw":
                result = store.withdraw_training_use(opts.kind, opts.identity, opts.reason)
            else:
                result = store.current_training_use(opts.kind, opts.identity, withdrawn=unavailable)
                success = result["usable"]
        sys.stdout.write(json.dumps(result, sort_keys=True) + "\n")
        return 0 if success else 2
    except LanguageError as error:
        diagnostic = {"code": error.code, "message": error.message, "span": export(error.span)}
        sys.stdout.write(json.dumps({"format":"scicert-training-cli-error/1","diagnostics":[diagnostic]}) + "\n")
        return 2
    except (VerificationError, OSError, sqlite3.Error) as error:
        diagnostic = error.diagnostic() if isinstance(error, VerificationError) else {
            "code":"TRAINING_IO_ERROR", "message":str(error), "path":""}
        sys.stdout.write(json.dumps({"format":"scicert-training-cli-error/1","diagnostics":[diagnostic]}) + "\n")
        return 2
