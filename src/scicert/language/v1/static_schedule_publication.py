"""Publish and reproduce an installed nontemporal scientific schedule."""

from pathlib import Path

from scicert.core.codec import canonical, decode, raw_digest
from scicert.core.errors import require
from scicert.core.identity import build_identity, registry_identity
from scicert.evidence.geolean_handoff_common import LIMITS, fields
from scicert.evidence.published_originals import (
    PublishedOriginals, open_publication, validate_file_inventory, write_publication,
)
from scicert.evidence.scientific_schedule import produce_static_scientific_schedule

from .api import run_workflow
from .compiler import canonical as workflow_bytes
from .scientific import bind_source


MANIFEST = "static-schedule-publication.json"
FORMAT = "scicert-static-schedule-publication/1"
REVIEW = "scicert-static-schedule-publication-review/1"
_PROFILE = "dynamics.scientific_schedule"
_PREFIX = "STATIC_SCHEDULE_PUBLICATION"
_INPUTS = ("source_sha256", "selection_sha256", "method_sha256")
_OUTPUTS = ("report_sha256", "workflow_sha256")


def _build(source, selection, method, *, pins, binding):
    require(all(raw_digest(raw) == pins[role] for role, raw in zip(_INPUTS, (source, selection, method), strict=True)),
            _PREFIX + "_INPUT")
    admitted = bind_source(source).binding(binding)
    require(admitted.profile == _PROFILE and admitted.value["kind"] == "static"
            and admitted.value["request_digest"] == pins["selection_sha256"]
            and admitted.value["method_digest"] == pins["method_sha256"], _PREFIX + "_PROFILE")
    checker, registry = build_identity(), registry_identity()
    report = produce_static_scientific_schedule(selection, method, adopted_digest=pins["selection_sha256"],
                                                method_digest=pins["method_sha256"])
    report_pin = raw_digest(report)
    require(report_pin == admitted.value["packet_digest"], _PREFIX + "_REPORT_PIN")
    workflow = run_workflow(source, requests={binding: selection},
                            attachments={report_pin: report, pins["method_sha256"]: method})
    for name, expected in (("execute", "SUCCESS"), ("verify", "VERIFICATION_COMPLETED"), ("replay", "REPLAYED")):
        require(workflow["layers"][name]["status"] == expected, _PREFIX + "_WORKFLOW", name)
    checked = workflow["evidence"]["verification"]["results"][binding]["scientific_schedule"]
    require(checked["kind"] == "static" and checked["report_sha256"] == report_pin
            and checked["selection_sha256"] == pins["selection_sha256"]
            and checked["method"]["sha256"] == pins["method_sha256"], _PREFIX + "_RESULT")
    require((checker, registry) == (build_identity(), registry_identity()), _PREFIX + "_CANDIDATE")
    workflow_raw = workflow_bytes(workflow)
    workflow_pin = raw_digest(workflow_raw)
    objects = {
        pins["source_sha256"]: source, pins["selection_sha256"]: selection, pins["method_sha256"]: method,
        report_pin: report, workflow_pin: workflow_raw,
    }
    require(len(objects) == len(_INPUTS) + len(_OUTPUTS), _PREFIX + "_ALIASES")
    files = {pin: {"path": "objects/" + pin[7:], "sha256": pin, "bytes": len(raw)}
             for pin, raw in objects.items()}
    _validate_inventory(files)
    manifest = {"format": FORMAT, **pins, "report_sha256": report_pin, "workflow_sha256": workflow_pin,
                "binding": binding, "checker_build": checker, "registry_digest": registry,
                "files": files, "native_kernel_checked": False, "physical_qualification_established": False}
    return manifest, objects, checked


def _validate_inventory(files):
    validate_file_inventory(files, max_files=len(_INPUTS) + len(_OUTPUTS), max_file_bytes=LIMITS.bytes,
                            total_limit=LIMITS.bytes, diagnostic_prefix=_PREFIX)


def publish_static_schedule(source, selection, method, *, source_sha256, selection_sha256, method_sha256,
                            binding, output):
    output = Path(output)
    require(not output.exists() and not output.is_symlink(), _PREFIX + "_OUTPUT_EXISTS")
    pins = dict(zip(_INPUTS, (source_sha256, selection_sha256, method_sha256), strict=True))
    manifest, objects, _ = _build(source, selection, method, pins=pins, binding=binding)
    write_publication(output, MANIFEST, canonical(manifest, LIMITS), objects, manifest["files"])
    return manifest


def review_static_schedule_publication(path, *, publication_sha256, source_sha256, selection_sha256,
                                       method_sha256, binding, expected_execution=None, restricted=frozenset()):
    """Recompute the selected report and workflow and match all archived original bytes."""
    pins = dict(zip(_INPUTS, (source_sha256, selection_sha256, method_sha256), strict=True))
    with open_publication(path, MANIFEST, manifest_limit=LIMITS.bytes, diagnostic_prefix=_PREFIX) as (raw, directory):
        require(raw_digest(raw) == publication_sha256, _PREFIX + "_PIN")
        manifest = fields(decode(raw, LIMITS), (
            "format", *_INPUTS, *_OUTPUTS, "binding", "checker_build", "registry_digest", "files",
            "native_kernel_checked", "physical_qualification_established",
        ), _PREFIX + "_FIELDS")
        require(manifest["format"] == FORMAT and manifest["binding"] == binding
                and all(manifest[name] == pin for name, pin in pins.items()), _PREFIX + "_INPUT")
        require((manifest["checker_build"], manifest["registry_digest"]) == (build_identity(), registry_identity()),
                _PREFIX + "_CANDIDATE")
        if expected_execution is not None:
            require(fields(expected_execution, _OUTPUTS, _PREFIX + "_EXECUTION")
                    == {name: manifest[name] for name in _OUTPUTS}, _PREFIX + "_EXECUTION")
        files = manifest["files"]
        _validate_inventory(files)
        names = (*_INPUTS, *_OUTPUTS)
        require(all(type(manifest[name]) is str for name in names), _PREFIX + "_FILES")
        roster = {manifest[name] for name in names}
        require(roster == files.keys() and len(roster) == len(_INPUTS) + len(_OUTPUTS), _PREFIX + "_FILES")
        require(restricted.isdisjoint({publication_sha256, manifest["checker_build"], manifest["registry_digest"],
                                       _PROFILE, "profile:" + _PROFILE, *roster}), _PREFIX + "_RESTRICTED")
        reader = PublishedOriginals(directory, files, max_file_bytes=LIMITS.bytes, diagnostic_prefix=_PREFIX)
        rebuilt, _, checked = _build(*(reader[pins[name]] for name in _INPUTS), pins=pins, binding=binding)
        require(canonical(rebuilt, LIMITS) == raw, _PREFIX + "_MISMATCH")
        reader.verify_remaining()
    return {"format": REVIEW, "status": "REPRODUCED", "publication_sha256": publication_sha256,
            **{name: manifest[name] for name in (*_INPUTS, *_OUTPUTS, "checker_build", "registry_digest")},
            "conditional_schedule": checked, "scientific_qualification_established": False}
