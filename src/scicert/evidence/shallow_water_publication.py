"""Publish exact shallow-water inputs for the independent finite-volume checker."""

import argparse
from pathlib import Path
import sys

from ..core.budget import Limits
from ..core.codec import canonical, digest, raw_digest
from ..core.errors import VerificationError, require
from ..language.v1.ast import LanguageError
from ..language.v1.physical_shallow_water import PROFILE
from ..language.v1.scientific import bind_source
from .host_originals import HostOriginals
from .published_originals import write_publication
from .workload_measurement import _digest


FORMAT = "scicert-physical-shallow-water-originals/1"
MARKER = "shallow-water-originals.json"
INPUT_ROLES = ("source", "request", "mesh", "witness")
REPORT_FIELDS = ("status", "verification_scope", "request_sha256", "physical_model_digest", "shallow_water")
_CODE = "SHALLOW_WATER_ORIGINAL_PUBLICATION"
_INPUT_LIMIT = 65_536
_ARCHIVE_LIMITS = Limits(bytes=1_048_576, depth=24, nodes=131_072, string_chars=8192)


def _require_roster(pins):
    require(pins.keys() == set(INPUT_ROLES) and all(_digest(pin) for pin in pins.values())
            and len(set(pins.values())) == len(INPUT_ROLES), _CODE + "_ROLES")


def _verified_projection(model, originals, pins):
    _require_roster(pins)
    require(originals.keys() == pins.keys(), _CODE + "_ROLES")
    for role, raw in originals.items():
        require(type(raw) is bytes and 0 < len(raw) <= _INPUT_LIMIT and raw_digest(raw) == pins[role],
                _CODE + "_ORIGINAL", role)

    selected = bind_source(originals["source"]).binding(model)
    checked = selected.verify(request=originals["request"], attachments={
        pins[role]: originals[role] for role in ("mesh", "witness")
    })
    typed_model = selected.value
    model_identity = digest(typed_model, _ARCHIVE_LIMITS)
    hydro = checked.get("shallow_water")
    require(type(hydro) is dict and hydro.get("profile") == PROFILE
            and checked.get("physical_model_digest") == model_identity
            and checked.get("request_sha256") == pins["request"]
            and hydro.get("mesh_sha256") == pins["mesh"] and hydro.get("witness_sha256") == pins["witness"]
            and checked["status"] in {"LOCAL_DECISION_VERIFIED", "REJECTED"}, _CODE + "_PROJECTION")
    report = {key: checked[key] for key in REPORT_FIELDS}
    return typed_model, model_identity, report


def publish_shallow_water_originals(output, *, model, originals, pins):
    """Publish the selected source and the exact local verifier projection, including adverse results."""
    typed_model, model_identity, report = _verified_projection(model, originals, pins)
    material = {**originals, "model": canonical(typed_model, _ARCHIVE_LIMITS),
                "report": canonical(report, _ARCHIVE_LIMITS)}
    roles, files, content = {}, {}, {}
    for role, raw in material.items():
        pin = raw_digest(raw)
        require(pin not in files, _CODE + "_ROLES", role)
        entry = {"path": "objects/" + pin.removeprefix("sha256:"), "sha256": pin, "bytes": len(raw)}
        roles[role], files[pin], content[pin] = entry, entry, raw
    manifest = {
        "format": FORMAT, "profile": PROFILE, "model": model, "model_digest": model_identity,
        "status": report["status"], "roles": roles, "files": files,
        "native_proof_established": False, "field_qualification_established": False,
    }
    write_publication(output, MARKER, canonical(manifest, _ARCHIVE_LIMITS), content, files)
    return manifest


def main(argv=None):
    argv = sys.argv[1:] if argv is None else argv
    if argv and argv[0] == "prepare-source-report-proof":
        from .shallow_water_formal import main as prepare

        return prepare(argv[1:])
    if argv and argv[0] == "review-source-report-replay":
        from .shallow_water_replay import main as review

        return review(argv[1:])
    parser = argparse.ArgumentParser(
        description=__doc__,
        epilog="Use prepare-source-report-proof to select a formal input archive or review-source-report-replay to review a retained replay.",
    )
    parser.add_argument("--model", required=True)
    parser.add_argument("--output", required=True, type=Path)
    for role in INPUT_ROLES:
        parser.add_argument("--" + role, required=True, type=Path)
        parser.add_argument("--" + role + "-sha256", required=True)
    args = parser.parse_args(argv)
    try:
        pins = {role: getattr(args, role + "_sha256") for role in INPUT_ROLES}
        _require_roster(pins)
        originals = {}
        for role in INPUT_ROLES:
            path = getattr(args, role)
            host = HostOriginals(path.parent, diagnostic_prefix=_CODE, total_limit=_INPUT_LIMIT)
            originals[role] = host.read({"path": path.name, "sha256": pins[role]}, limit=_INPUT_LIMIT)
        publish_shallow_water_originals(args.output, model=args.model, originals=originals, pins=pins)
    except (OSError, ValueError, LanguageError, VerificationError) as error:
        parser.exit(2, f"{error}\n")
    return 0
