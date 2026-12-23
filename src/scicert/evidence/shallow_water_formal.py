"""Prepare the exact W43 authored shallow-water source-to-report proof request."""

import argparse
from pathlib import Path

from ..core.codec import canonical, decode, raw_digest
from ..core.errors import VerificationError, require
from ..language.v1.ast import LanguageError
from ..language.v1.cli import write_bytes_new
from .geolean_handoff_common import fields
from .published_originals import PublishedOriginals, open_publication, validate_file_inventory
from .shallow_water_publication import (
    FORMAT as ORIGINALS_FORMAT, INPUT_ROLES, MARKER, PROFILE, _ARCHIVE_LIMITS, _INPUT_LIMIT, _verified_projection,
)
from .workload_measurement import _digest


FORMAT = "scicert-w43-shallow-water-source-report-proof-request/1"
PRODUCER = "GL-W43-LANG01-HANDOFF"
DECLARATION = "W43ShallowWaterOriginalInput.originalShallowWaterSourceReport"
FLUX_AUDITS = tuple("GeoLean.Dynamics.ShallowWaterFlux." + name for name in (
    "wallWaterFlux_zero", "wallMomentumFlux_signed", "inventory_of_zero_local_residuals", "face_signal_sound",
))
_ROLES = (*INPUT_ROLES, "model", "report")
_CODE = "W43_SHALLOW_WATER_SOURCE_REPORT"


def _select(publication, pin):
    require(_digest(pin), _CODE + "_PUBLICATION")
    with open_publication(publication, MARKER, manifest_limit=_ARCHIVE_LIMITS.bytes, diagnostic_prefix=_CODE) as (
        raw, directory,
    ):
        require(raw_digest(raw) == pin, _CODE + "_PUBLICATION")
        manifest = fields(decode(raw, _ARCHIVE_LIMITS), (
            "format", "profile", "model", "model_digest", "status", "roles", "files", "native_proof_established",
            "field_qualification_established",
        ), _CODE + "_PUBLICATION")
        require(raw == canonical(manifest, _ARCHIVE_LIMITS)
                and (manifest["format"], manifest["profile"]) == (ORIGINALS_FORMAT, PROFILE)
                and manifest["native_proof_established"] is manifest["field_qualification_established"] is False
                and type(manifest["model"]) is str and manifest["model"], _CODE + "_PUBLICATION")
        roles = fields(manifest["roles"], _ROLES, _CODE + "_ROLES")
        files = manifest["files"]
        validate_file_inventory(files, max_files=len(_ROLES), max_file_bytes=_ARCHIVE_LIMITS.bytes,
                                total_limit=len(INPUT_ROLES) * _INPUT_LIMIT + 2 * _ARCHIVE_LIMITS.bytes,
                                diagnostic_prefix=_CODE)
        pins = {role: fields(entry, ("path", "sha256", "bytes"), _CODE + "_ROLES")["sha256"]
                for role, entry in roles.items()}
        require(all(map(_digest, pins.values())) and len(set(pins.values())) == len(_ROLES)
                and pin not in files and files.keys() == set(pins.values())
                and all(files[digest] == roles[role] for role, digest in pins.items()), _CODE + "_ROLES")
        stored = PublishedOriginals(directory, files, max_file_bytes=_ARCHIVE_LIMITS.bytes, diagnostic_prefix=_CODE)
        originals = {role: stored.read(digest, limit=_INPUT_LIMIT if role in INPUT_ROLES else _ARCHIVE_LIMITS.bytes)
                     for role, digest in pins.items()}
        typed_model, model_identity, report = _verified_projection(
            manifest["model"], {role: originals[role] for role in INPUT_ROLES},
            {role: pins[role] for role in INPUT_ROLES},
        )
        require(manifest["model_digest"] == model_identity and manifest["status"] == report["status"]
                and originals["model"] == canonical(typed_model, _ARCHIVE_LIMITS)
                and originals["report"] == canonical(report, _ARCHIVE_LIMITS), _CODE + "_PROJECTION")
        stored.verify_remaining()
    return manifest, pins


def source_report_proof_request(publication, pin):
    """Select exact originals and statements for the scoped GeoLean replay."""
    manifest, pins = _select(publication, pin)
    statement = {
        "format": "scicert-w43-shallow-water-source-report-statement/1",
        "declaration": DECLARATION,
        "publication_sha256": pin,
        "profile": PROFILE,
        "model": manifest["model"],
        "physical_model_digest": manifest["model_digest"],
        "local_decision": manifest["status"],
        "original_sha256": pins,
        "condition": "The admitted closed SI source matches the typed model and the finite-volume calculation matches the original report.",
    }
    return {
        "format": FORMAT, "task_id": PRODUCER, "status": "EXACT_SOURCE_REPORT_INPUTS_SELECTED",
        "publication_sha256": pin, "originals": manifest["roles"],
        "statement": statement, "statement_sha256": raw_digest(canonical(statement, _ARCHIVE_LIMITS)),
        "replay": {
            "renderer": "tools/render_scicert_shallow_water_input.py",
            "expectation": "source-report",
            "required_named_axiom_audits": [DECLARATION, *FLUX_AUDITS],
        },
        "native_proof_established": False, "continuous_dynamics_enclosure_established": False,
        "field_qualification_established": False,
    }


def prepare_source_report_proof(publication, pin, *, output):
    """Write the independently selected source-report request as a new original."""
    publication, output = Path(publication), Path(output)
    require(not output.resolve().is_relative_to(publication.parent.resolve(strict=True)), _CODE + "_OUTPUT")
    request = source_report_proof_request(publication, pin)
    raw = canonical(request, _ARCHIVE_LIMITS)
    write_bytes_new(output, raw)
    return {"proof_request_sha256": raw_digest(raw), **request}


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--publication", type=Path, required=True)
    parser.add_argument("--publication-sha256", required=True)
    parser.add_argument("--output", type=Path, required=True)
    args = parser.parse_args(argv)
    try:
        result = prepare_source_report_proof(args.publication, args.publication_sha256, output=args.output)
    except (OSError, ValueError, LanguageError, VerificationError) as error:
        parser.exit(2, f"{error}\n")
    print(result["proof_request_sha256"])
    return 0
