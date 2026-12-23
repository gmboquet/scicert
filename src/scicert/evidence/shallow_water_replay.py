"""Check the retained GeoLean source-report replay against the current shallow-water originals."""

import argparse
from pathlib import Path

from ..core import proof_environment as pe
from ..core.budget import Limits
from ..core.codec import canonical, decode, raw_digest
from ..core.errors import VerificationError, require
from ..core.lean_audit import audit, axiom_reports
from ..language.v1.ast import LanguageError
from ..language.v1.cli import write_bytes_new
from .geolean_handoff_common import MAX_AXIOM_LOG_BYTES, MAX_ORIGINAL_BYTES, MAX_TOTAL_BYTES, fields
from .host_originals import HostOriginals
from .planned_artifacts import canonical_path
from .shallow_water_formal import DECLARATION, FLUX_AUDITS, PRODUCER, source_report_proof_request
from .shallow_water_publication import MARKER, _ARCHIVE_LIMITS
from .workload_measurement import _digest


REQUEST = "scicert-w43-shallow-water-source-report-replay-request/1"
IMPORTS = "scicert-w43-shallow-water-source-report-replay-imports/1"
REPORT = "geolean-w43-shallow-water-source-report-replay/1"
RESULT = "scicert-w43-shallow-water-retained-replay-review/1"
_CODE = "W43_SHALLOW_WATER_RETAINED_REPLAY"
_LIMITS = Limits(bytes=65_536, depth=16, nodes=8192)
_IMPORT_LIMITS = Limits(bytes=2 * 1024 * 1024, depth=12, nodes=30_000)
_REFS = ("publication", "prepared_request", "proof_environment", "import_inventory")
_PINS = ("compiler_sha256", "proof_source_sha256")
_AUDITS = (DECLARATION, *FLUX_AUDITS)
_ARTIFACTS = {"proof_source_sha256": ("ShallowWaterSourceInput.lean", MAX_ORIGINAL_BYTES),
              "proof_object_sha256": ("ShallowWaterSourceInput.olean", MAX_ORIGINAL_BYTES),
              "axiom_log_sha256": ("axioms.log", MAX_AXIOM_LOG_BYTES)}


def _selection(raw, pin):
    code = _CODE + "_SELECTION"
    selected = fields(decode(raw, _LIMITS), ("format", "task_id", "audit_declarations", *_REFS, *_PINS), code)
    require(raw == canonical(selected, _LIMITS) and (selected["format"], selected["task_id"]) == (REQUEST, PRODUCER)
            and selected["audit_declarations"] == list(_AUDITS), code)
    refs = [fields(selected[role], ("path", "sha256"), code) for role in _REFS]
    pins = [pin, *(selected[key] for key in _PINS), *(ref["sha256"] for ref in refs)]
    require(all(map(_digest, pins)) and len(set(pins)) == len(pins)
            and all(canonical_path(ref["path"]) for ref in refs)
            and len({ref["path"].casefold() for ref in refs}) == len(refs)
            and Path(selected["publication"]["path"]).name == MARKER, code)
    return selected


def _environment(environment_raw, imports_raw, selection):
    code = _CODE + "_ENVIRONMENT"
    environment = pe.decode(environment_raw)
    pe._metadata(environment)
    compiler = selection["compiler_sha256"]
    inventory = environment["inventory"]
    require(environment_raw == pe.canonical(environment) and environment["format"] == pe.GEOLEAN_FORMAT
            and inventory[environment["compiler"]["relative_path"]]["sha256"] == compiler, code)
    imports = fields(decode(imports_raw, _IMPORT_LIMITS),
                     ("format", "proof_environment_sha256", "compiler_sha256", "modules"), code)
    require(imports_raw == canonical(imports, _IMPORT_LIMITS) and imports["format"] == IMPORTS
            and imports["proof_environment_sha256"] == selection["proof_environment"]["sha256"]
            and imports["compiler_sha256"] == compiler, code)
    modules = imports["modules"]
    mandatory = {"GeoLean.Dynamics.ShallowWaterOriginals", "GeoLean.Dynamics.ShallowWaterFlux",
                 "GeoLean.Language.V1.Parser"}
    require(type(modules) is dict and mandatory <= modules.keys() and len(modules) <= 1024, code)
    for name, entry in modules.items():
        parts = name.split(".")
        require(parts[0] == "GeoLean" and all(part.isascii() and part.isidentifier() for part in parts), code)
        row = fields(entry, ("source_sha256", "object_sha256"), code)
        module_path = "/".join(parts)
        for path, role in ((f"project/lean/{module_path}.lean", "source_sha256"),
                           (f"project/.lake/build/lib/lean/{module_path}.olean", "object_sha256")):
            artifact = inventory.get(path, {})
            require(artifact.get("type") == "file" and artifact.get("bytes", 0) > 0
                    and artifact.get("sha256") == row[role], code, path=name)


def review_source_report_replay(request_path, request_pin, report_path, report_pin):
    """Verify original replay materials and audit records under the selected request identities."""
    request_path, report_path = Path(request_path), Path(report_path)
    require(report_path.name == "report.json" and request_pin != report_pin, _CODE + "_SELECTION")
    selected_originals = HostOriginals(request_path.parent, diagnostic_prefix=_CODE, total_limit=MAX_TOTAL_BYTES)
    request_raw = selected_originals.read({"path": request_path.name, "sha256": request_pin}, limit=_LIMITS.bytes)
    selected = _selection(request_raw, request_pin)
    publication = selected["publication"]
    publication_path = selected_originals._path(publication)
    require(publication_path.name == MARKER, _CODE + "_SELECTION")
    publication_raw = selected_originals.read(publication, limit=_ARCHIVE_LIMITS.bytes)
    prepared_pin = selected["prepared_request"]["sha256"]
    prepared_raw = selected_originals.read(selected["prepared_request"], limit=_ARCHIVE_LIMITS.bytes)
    prepared = source_report_proof_request(publication_path, publication["sha256"])
    require(prepared_raw == canonical(prepared, _ARCHIVE_LIMITS), _CODE + "_PREPARED_REQUEST")
    statement = prepared["statement"]
    environment_raw = selected_originals.read(selected["proof_environment"], limit=pe.MAX_MANIFEST)
    imports_raw = selected_originals.read(selected["import_inventory"], limit=_IMPORT_LIMITS.bytes)
    _environment(environment_raw, imports_raw, selected)

    retained = HostOriginals(report_path.parent, diagnostic_prefix=_CODE, total_limit=MAX_TOTAL_BYTES)

    def read(name, pin, maximum):
        return retained.read({"path": name, "sha256": pin}, limit=maximum)

    raw = read(report_path.name, report_pin, _LIMITS.bytes)
    expected = {
        "format": REPORT, "status": "COMPLETED", "task_id": PRODUCER, "exit_code": 0,
        "replay_request_sha256": request_pin, "prepared_request_sha256": prepared_pin,
        "publication_sha256": publication["sha256"], "statement_sha256": prepared["statement_sha256"],
        **{key: statement[key] for key in ("local_decision", "physical_model_digest", "original_sha256")},
        **{key + "_sha256": selected[key]["sha256"] for key in ("proof_environment", "import_inventory")},
        **{key: selected[key] for key in _PINS}, "audit_declarations": list(_AUDITS), "kernel_checked": True,
        "continuous_dynamics_enclosure_established": False, "field_qualification_established": False,
    }
    report = fields(decode(raw, _LIMITS), (*expected, "proof_object_sha256", "axiom_log_sha256"), _CODE + "_REPORT")
    proof_roots = (report_pin, report["proof_object_sha256"], report["axiom_log_sha256"])
    bound = {**expected, "proof_object_sha256": proof_roots[1], "axiom_log_sha256": proof_roots[2]}
    occupied = {request_pin, *(selected[key] for key in _PINS), *(selected[role]["sha256"] for role in _REFS),
                prepared["statement_sha256"], *statement["original_sha256"].values()}
    require(raw == canonical(bound, _LIMITS) and all(map(_digest, proof_roots)) and len(set(proof_roots)) == 3
            and occupied.isdisjoint(proof_roots), _CODE + "_REPORT")

    originals = (
        ("replay-request.json", request_pin, request_raw), ("prepared-request.json", prepared_pin, prepared_raw),
        (MARKER, publication["sha256"], publication_raw), ("proof-environment.json", expected["proof_environment_sha256"], environment_raw),
        ("import-inventory.json", expected["import_inventory_sha256"], imports_raw),
    )
    require(all(read(name, pin, len(payload)) == payload for name, pin, payload in originals), _CODE + "_ORIGINALS")
    artifacts = {role: read(name, report[role], maximum) for role, (name, maximum) in _ARTIFACTS.items()}
    log = artifacts["axiom_log_sha256"].decode("utf-8")
    audited = audit(log, _AUDITS)
    require(all(row["passed"] and len(axiom_reports(log, name)) == 1 for name, row in audited.items()), _CODE + "_AUDITS")
    return {
        "format": RESULT, "status": "RETAINED_REPLAY_MATCHES_CURRENT_SOURCE_REPORT", "task_id": PRODUCER,
        "replay_report_sha256": report_pin, **{key: report[key] for key in (
            "replay_request_sha256", "prepared_request_sha256", "publication_sha256", "statement_sha256",
            "local_decision", "physical_model_digest", "original_sha256", "proof_environment_sha256",
            "import_inventory_sha256", "compiler_sha256", *_ARTIFACTS,
        )}, "named_axiom_audits": audited, "runner_reported_kernel_check": True,
        "execution_observed_by_scicert": False, "local_kernel_replay_established": False,
        "continuous_dynamics_enclosure_established": False, "field_qualification_established": False,
    }


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    for role in ("request", "report"):
        parser.add_argument("--" + role, type=Path, required=True)
        parser.add_argument("--" + role + "-sha256", required=True)
    parser.add_argument("--output", type=Path, required=True)
    args = parser.parse_args(argv)
    try:
        result = review_source_report_replay(args.request, args.request_sha256, args.report, args.report_sha256)
        write_bytes_new(args.output, canonical(result, _LIMITS))
    except (OSError, ValueError, LanguageError, VerificationError) as error:
        parser.exit(2, f"{error}\n")
    return 0
