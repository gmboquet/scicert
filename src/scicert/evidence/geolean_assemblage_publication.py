"""Bind a published GeoLean finite assemblage result to a selected SciCert input."""

from pathlib import Path
import re

from ..core.budget import Limits
from ..core.codec import canonical, decode, raw_digest
from ..core.errors import VerificationError, require
from ..core.lean_audit import audit_declaration, axiom_reports
from ..language.v1.ast import LanguageError
from ..language.v1.certificates import decode_diagnostic_document
from .geolean_handoff_common import MAX_ORIGINAL_BYTES, fields
from .host_originals import HostOriginals


APPROVAL_FORMAT = "scicert-w46-sci02-assemblage-publication-approval/1"
MANIFEST_FORMAT = "geolean-original-assemblage-study/1"
PROOF_FORMAT = "geolean-original-assemblage-study-proof/1"
REFUSAL_FORMAT = "geolean-original-assemblage-study-refusal/1"
REPORT_FORMAT = "geolean-original-assemblage-study-result/1"
CODE = "W46_ASSEMBLAGE_PUBLICATION"
_LIMITS = Limits(bytes=262_144, depth=32, nodes=32_768)
_PIN = re.compile(r"sha256:[0-9a-f]{64}")
_METHODS = tuple("GeoLean.Validation.AssemblageObservation." + name for name in (
    "DyadicBracket.finish", "checkOriginalStudy", "checkSelectedOriginalStudy",
    "CheckedSelectedOriginalStudy.result_sources", "CheckedSelectedOriginalStudy.result_sound",
    "CheckedSelectedOriginalStudy.report_exact_sources",
))
_PROOF_FILES = {"Proof.lean", "Proof.olean", "selected-manifest.json", "compiler-execution.json"}
_RUNTIME_FIELDS = ("runner_sha256", "checker_build", "registry", "compiler_sha256", "environment_sha256",
                   "owned_library_manifest_sha256")
_REPORT_PREFIX = "GEOLEAN_ASSEMBLAGE_RESULT "


def _pin(value):
    return type(value) is str and _PIN.fullmatch(value) is not None


def _references(manifest):
    """Collect the measured documents, leaving chronology/exposure as selectors."""
    code = CODE + "_MANIFEST"
    fields(manifest, ("format", "packet", "evidence", "observation_register", "chronology", "assay",
                      "acquisitions", "ancestry", "exposure", "references"), code)
    require(manifest["format"] == MANIFEST_FORMAT, code)

    def rows(value):
        require(type(value) is list and len(value) <= 128, code)
        return value

    references = [manifest[role] for role in ("packet", "observation_register", "assay", "ancestry")]
    references += rows(manifest["evidence"])
    for acquisition in rows(manifest["acquisitions"]):
        fields(acquisition, ("acquisition", "genealogy"), code)
        references.extend(acquisition.values())
    streams = fields(manifest["references"], ("reference", "taphonomy", "classification", "genealogies"), code)
    for role in ("reference", "taphonomy", "classification"):
        stream = fields(streams[role], ("stream", "upstream"), code)
        references.append(stream["stream"])
        references += rows(stream["upstream"])
    references += rows(streams["genealogies"])
    return _inventory(references, code)


def _inventory(rows, code):
    require(type(rows) is list and 0 < len(rows) <= 128, code)
    sizes = {}
    for row in rows:
        fields(row, ("sha256", "bytes"), code)
        pin, size = row["sha256"], row["bytes"]
        require(_pin(pin) and type(size) is int and 0 < size <= _LIMITS.bytes
                and sizes.setdefault(pin, size) == size, code)
    return sizes


def _kernel_binding(evidence, execution, selected, artifacts, theorem):
    code = CODE + "_KERNEL"
    require(type(evidence) is dict and all(evidence.get(flag) is True for flag in (
        "accepted", "kernel_checked", "per_input_kernel_proof",
    )), code)
    env = evidence.get("proof_environment")
    owned = evidence.get("owned_library")
    command = fields(evidence.get("input_command"), ("arguments", "compiler_sha256", "returncode"), code)
    require(type(env) is dict and env.get("manifest_sha256") == selected["environment_sha256"]
            and type(owned) is dict and owned.get("manifest_sha256") == selected["owned_library_manifest_sha256"]
            and evidence.get("checker_build") == selected["checker_build"]
            and evidence.get("registry") == selected["registry"], code)
    source_pin, object_pin = artifacts["Proof.lean"], artifacts["Proof.olean"]
    require(evidence.get("proof_source_sha256") == source_pin and evidence.get("proof_object_sha256") == object_pin, code)
    diagnostics = evidence.get("input_diagnostics")
    require(type(diagnostics) is str, code)
    identity = {key: value for key, value in execution.items() if key != "execution_sha256"}
    argv = execution.get("argv")
    require(type(argv) is list and len(argv) >= 3 and
            all(type(arg) is str and arg for arg in argv)
            and [*argv[1:-2], "<proof-object>", "<proof-source>"] == command["arguments"]
            and [Path(arg).name for arg in argv[-2:]] == ["Proof.olean", "Proof.lean"], code)
    require(execution.get("execution_sha256") == evidence.get("compiler_execution_sha256")
            == raw_digest(canonical(identity, _LIMITS))
            and execution.get("kind") == "input" and execution.get("timed_out") is False
            and type(execution.get("returncode")) is type(command["returncode"]) is int
            and execution["returncode"] == command["returncode"] == 0
            and execution.get("source_sha256") == source_pin and execution.get("object_sha256") == object_pin
            and execution.get("compiler_sha256") == command["compiler_sha256"] == selected["compiler_sha256"]
            and execution.get("environment_sha256") == selected["environment_sha256"]
            and execution.get("diagnostics_sha256") == raw_digest(diagnostics.encode("utf-8")), code)

    code = CODE + "_AXIOMS"
    input_audits = fields(evidence.get("input_audits"), (theorem,), code)
    method_audits = fields(evidence.get("method_audits"), _METHODS, code)
    comps = evidence.get("method_compilations")
    require(type(comps) is list and all(type(item) is dict and type(item.get("diagnostics")) is str
                                       for item in comps), code)
    streams = tuple(item["diagnostics"] for item in comps)
    for name, reported in {**input_audits, **method_audits}.items():
        logs = (diagnostics,) if name == theorem else streams
        measured = audit_declaration(logs[0], name, additional_diagnostics=logs[1:]) if logs else {}
        require(measured.get("passed") is True and canonical(measured, _LIMITS) == canonical(reported, _LIMITS)
                and sum(len(axiom_reports(log, name)) for log in logs) == 1, code, name)
    return diagnostics


def review_assemblage_publication(folder, approval_raw, approval_pin, *, candidate, request, unavailable=()):
    """Check selected original publication bytes and their retained conditional proof metadata.

    The host selects the exact candidate, SciCert request, matching GeoLean
    source manifest and publication receipt. This consumer reads the retained
    archive and leaves fresh kernel replay and scientific adoption open.
    """
    unavailable = frozenset(unavailable)
    code = CODE + "_APPROVAL"
    require(type(approval_raw) is bytes and _pin(approval_pin) and raw_digest(approval_raw) == approval_pin,
            code)
    approval = fields(decode(approval_raw, _LIMITS), (
        "format", "candidate", "request_sha256", "manifest_sha256", "receipt_sha256", "runtime", "outcome", "report_sha256",
    ), code)
    candidate_fields = ("source_digest", "build_digest", "registry_digest")
    fields(candidate, candidate_fields, code)
    runtime = fields(approval["runtime"], _RUNTIME_FIELDS, code)
    require(approval["format"] == APPROVAL_FORMAT and approval["candidate"] == candidate
            and type(request) is bytes and 0 < len(request) <= _LIMITS.bytes
            and raw_digest(request) == approval["request_sha256"]
            and approval["outcome"] in ("accepted", "calibration_stale"), code)
    accepted = approval["outcome"] == "accepted"
    report_pin = approval["report_sha256"]
    require(_pin(report_pin) if accepted else report_pin is None, code)
    selected = {approval_pin, approval["request_sha256"]}
    for pin in (*candidate.values(), *runtime.values(), approval["manifest_sha256"], approval["receipt_sha256"],
                *((report_pin,) if accepted else ())):
        require(_pin(pin), code)
        selected.add(pin)
    require(selected.isdisjoint(unavailable), CODE + "_RESTRICTED")

    reader = HostOriginals(Path(folder), diagnostic_prefix=CODE, unavailable=unavailable)

    def original(path, pin, limit):
        return reader.read({"path": path, "sha256": pin}, limit=limit)

    receipt_raw = original("receipt.json", approval["receipt_sha256"], 2_097_152)
    try:
        receipt = decode_diagnostic_document(receipt_raw)
    except LanguageError as error:
        raise VerificationError(CODE + "_RECEIPT") from error

    outcome_fields = ("report", "report_sha256") if accepted else ("refusal",)
    theorem = "OriginalAssemblageStudyInput." + ("accepted" if accepted else "refused")
    code = CODE + "_RECEIPT"
    fields(receipt, ("format", "manifest", "theorem", "kernel_evidence", "archive", *outcome_fields), code)
    require(receipt["format"] == (PROOF_FORMAT if accepted else REFUSAL_FORMAT) and receipt["theorem"] == theorem, code)
    archive = fields(receipt["archive"], ("runner_sha256", "originals", "artifacts"), code)
    pin_names = _PROOF_FILES | ({"report.json"} if accepted else set())
    artifacts = fields(archive["artifacts"], pin_names, code)
    require(archive["runner_sha256"] == runtime["runner_sha256"]
            and artifacts["selected-manifest.json"] == approval["manifest_sha256"]
            and (not accepted or artifacts["report.json"] == receipt["report_sha256"] == report_pin), code)

    manifest_raw = original("selected-manifest.json", approval["manifest_sha256"], _LIMITS.bytes)
    manifest = decode(manifest_raw, _LIMITS)
    require(receipt["manifest"] == {"bytes": len(manifest_raw), "sha256": approval["manifest_sha256"]}, code)
    inventory = _inventory(archive["originals"], CODE + "_ORIGINALS")
    require(len(inventory) == len(archive["originals"]) and inventory == _references(manifest), CODE + "_ORIGINALS")
    for pin, size in inventory.items():
        raw = original(f"originals/attachment/{pin[7:9]}/{pin[9:]}", pin, size)
        require(len(raw) == size, CODE + "_ORIGINALS", pin)

    proof_source = original("Proof.lean", artifacts["Proof.lean"], _LIMITS.bytes)
    require(bool(original("Proof.olean", artifacts["Proof.olean"], MAX_ORIGINAL_BYTES)), CODE + "_KERNEL")
    execution_raw = original("compiler-execution.json", artifacts["compiler-execution.json"], _LIMITS.bytes)
    execution = decode(execution_raw, _LIMITS)
    require(type(execution) is dict, CODE + "_KERNEL")
    diagnostics = _kernel_binding(receipt["kernel_evidence"], execution, runtime, artifacts, theorem)
    reports = [line[len(_REPORT_PREFIX):].encode("utf-8") for line in diagnostics.splitlines()
               if line.startswith(_REPORT_PREFIX)]
    report = None
    if accepted:
        report_raw = original("report.json", artifacts["report.json"], _LIMITS.bytes)
        report = decode(report_raw, _LIMITS)
        require(b"theorem accepted : outcome.toOption.isSome = true := by decide +kernel" in proof_source
                and reports == [report_raw] and canonical(report, _LIMITS) == canonical(receipt["report"], _LIMITS)
                and type(report) is dict and report.get("format") == REPORT_FORMAT
                and report.get("manifest") == receipt["manifest"] and report.get("sources") == manifest,
                CODE + "_REPORT")
    else:
        require(receipt["refusal"] == "calibration_stale" and not reports
                and b"| .error (.study (.calibration (.staleSupport _ _))) => true" in proof_source,
                CODE + "_REFUSAL")
    return {
        "candidate": candidate, "request_sha256": approval["request_sha256"],
        "approval_sha256": approval_pin, "receipt_sha256": approval["receipt_sha256"],
        "manifest": receipt["manifest"], "reopened_originals": len(inventory),
        "runtime": runtime, "theorem": theorem, "outcome": approval["outcome"], "report": report,
        "role_selectors": {"chronology": manifest["chronology"], "exposure": manifest["exposure"]},
        "fresh_kernel_replay_established": False, "field_transfer_qualification": "NOT_ESTABLISHED",
    }
