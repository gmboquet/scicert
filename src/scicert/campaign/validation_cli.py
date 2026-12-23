"""Read-only review of signed scientific validation receipts."""

import argparse
import json
from pathlib import Path
import sqlite3
import sys
from time import time

from ..core.errors import VerificationError, require
from ..core.lean_cli import add_lean_options, selected_lean
from ..language.v1.ast import LanguageError, export
from ..policy.trust_snapshot import read_trust_snapshot
from .forecast_register import ForecastRegister
from .installed_validation import REPLAY_METHODS


def main(argv=None):
    parser = argparse.ArgumentParser(prog="scicert campaign", description=__doc__)
    commands = parser.add_subparsers(dest="command", required=True)
    replay = commands.add_parser("replay-validation", help="Recompute a signed first-release validation")
    replay.add_argument("--profile", required=True, choices=tuple(REPLAY_METHODS))
    replay.add_argument("--register", required=True, type=Path, help="Existing forecast register in SQLite format")
    replay.add_argument("--issue", required=True, help="Expected forecast issue digest")
    replay.add_argument("--receipt", required=True, help="Expected validation receipt digest")
    replay.add_argument("--audit-head", required=True, help="Independently retained checkpoint covering the validation")
    replay.add_argument("--trust-snapshot", required=True, type=Path, help="Host-selected current trust snapshot JSON")
    replay.add_argument("--max-trust-age", required=True, type=int, help="Maximum trust snapshot age in seconds")
    replay.add_argument("--backend", choices=("strict-lean", "host-replay"), default="strict-lean",
                        help="Use fresh GeoLean verification or request host recomputation only")
    replay.add_argument("--proof-source", type=Path, help="Fresh .lean output path for strict-lean")
    add_lean_options(replay)
    installed = commands.add_parser("replay-installed-validation", help="Replay a host-pinned campaign from an exact wheel")
    installed.add_argument("--selection", required=True, type=Path, help="Host-selected campaign and original file pins")
    installed.add_argument("--selection-sha256", required=True, help="Independently selected raw SHA-256")
    installed.add_argument("--proof-source", required=True, type=Path, help="Fresh .lean path for the verification")
    installed.add_argument("--output", required=True, type=Path, help="Fresh installed replay receipt path")
    add_lean_options(installed)
    archive = commands.add_parser("archive-validation", help="Prepare one recorded validation for native graph replay")
    archive.add_argument("--register", required=True, type=Path, help="Existing forecast register in SQLite format")
    archive.add_argument("--issue", required=True, help="Expected forecast issue digest")
    archive.add_argument("--receipt", required=True, help="Expected validation receipt digest")
    archive.add_argument("--audit-head", required=True, help="Exact retained recorder checkpoint")
    archive.add_argument("--proof-environment-digest", required=True, help="Host-selected GeoLean environment pin")
    archive.add_argument("--attachment-store", required=True, type=Path, help="ContentStore for graph originals")
    archive.add_argument("--graph", required=True, type=Path, help="New graph packet path")
    args = parser.parse_args(argv)

    try:
        if args.command == "replay-installed-validation":
            from ..language.v1.cli import write_bytes_new
            from .installed_validation import replay_selected

            result = replay_selected(args, now=int(time()))
            raw = (json.dumps(result, sort_keys=True) + "\n").encode("utf-8")
            write_bytes_new(args.output, raw)
            sys.stdout.write(raw.decode("utf-8"))
            return 0
        register = ForecastRegister(args.register, read_only=True)
        if args.command == "archive-validation":
            from ..core.codec import raw_digest
            from ..core.store import ContentStore
            from ..language.v1.cli import write_bytes_new
            from .validation_archive import SIGNED_NODE, archive_validation

            require(not args.graph.exists() and not args.graph.is_symlink(), "OUTPUT_EXISTS")
            packet = archive_validation(register, ContentStore(args.attachment_store), args.issue, args.receipt,
                                        checkpoint=args.audit_head, environment=args.proof_environment_digest)
            write_bytes_new(args.graph, packet)
            sys.stdout.write(json.dumps({"format": "scicert-field-validation-archive/1", "graph_sha256": raw_digest(packet),
                                         "validation_node": SIGNED_NODE, "audit_head": args.audit_head},
                                        sort_keys=True) + "\n")
            return 0
        native = args.backend == "strict-lean"
        require((args.lean is not None, args.proof_source is not None) == (native, native),
                "FORECAST_REPLAY_NATIVE_OPTIONS", "Use --lean and --proof-source together with strict-lean")
        installation = selected_lean(args)
        with args.trust_snapshot.open("rb") as stream:
            trust = read_trust_snapshot(stream, error_code="FORECAST_REPLAY_TRUST")
        review = getattr(register, REPLAY_METHODS[args.profile])
        result = review(args.issue, args.receipt, trust=trust, now=int(time()), max_age=args.max_trust_age,
                        expected_audit_head=args.audit_head, installation=installation, proof_path=args.proof_source)
    except VerificationError as error:
        diagnostic = error.diagnostic()
    except LanguageError as error:
        diagnostic = {"code": error.code, "message": error.message, "span": export(error.span)}
    except (OSError, sqlite3.Error) as error:
        diagnostic = {"code": "IO_ERROR", "message": str(error), "path": ""}
    else:
        sys.stdout.write(json.dumps(result, sort_keys=True) + "\n")
        return 0

    sys.stdout.write(json.dumps({"format": "scicert-result/0.2", "roots": [], "diagnostics": [diagnostic]}) + "\n")
    return 2
