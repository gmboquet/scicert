"""Publish and reproduce a selected temporal schedule and its observed originals."""

import argparse
from pathlib import Path

from scicert.core.codec import canonical, decode, raw_digest
from scicert.core.errors import VerificationError, require
from scicert.core.identity import build_identity, registry_identity
from scicert.evidence.geolean_handoff_common import LIMITS, fields
from scicert.evidence.host_originals import HostOriginals
from scicert.evidence.published_originals import (
    PublishedOriginals, open_publication, validate_file_inventory, write_publication,
)
from scicert.evidence.scientific_schedule import produce_temporal_scientific_schedule
from scicert.evidence.workload_measurement import _digest

from .api import run_workflow
from .compiler import canonical as workflow_bytes
from .scientific import MAX_ATTACHMENTS, bind_source


MANIFEST = "temporal-schedule-publication.json"
FORMAT = "scicert-temporal-schedule-publication/1"
REVIEW = "scicert-temporal-schedule-publication-review/1"
_PROFILE = "dynamics.scientific_schedule"
_PREFIX = "TEMPORAL_SCHEDULE_PUBLICATION"
_INPUTS = ("source_sha256", "selection_sha256", "method_sha256", "report_sha256")
_OUTPUT = "workflow_sha256"
_MAX_CONTEXT = MAX_ATTACHMENTS - 2


def _context_pins(selection, report, method_pin):
    pending = [decode(raw, LIMITS) for raw in (selection, report)]
    pins = set()
    while pending:
        node = pending.pop()
        if type(node) is dict and node.keys() == {"sha256", "bytes"}:
            require(_digest(node["sha256"]), _PREFIX + "_CONTEXT")
            pins.add(node["sha256"])
        elif type(node) is dict:
            pending.extend(node.values())
        elif type(node) is list:
            pending.extend(node)
    require(method_pin in pins and len(pins) <= _MAX_CONTEXT + 1, _PREFIX + "_CONTEXT")
    return pins - {method_pin}


def _validate_inventory(files):
    validate_file_inventory(files, max_files=len(_INPUTS) + 1 + _MAX_CONTEXT,
                            max_file_bytes=LIMITS.bytes, total_limit=LIMITS.bytes, diagnostic_prefix=_PREFIX)


def _build(source, selection, method, report, *, pins, binding, attachments):
    selected = (source, selection, method, report)
    require(all(type(raw) is bytes and 0 < len(raw) <= LIMITS.bytes and raw_digest(raw) == pins[role]
                for role, raw in zip(_INPUTS, selected, strict=True)), _PREFIX + "_INPUT")
    context = _context_pins(selection, report, pins["method_sha256"])
    require(type(attachments) is dict and context == attachments.keys()
            and all(type(raw) is bytes and 0 < len(raw) <= LIMITS.bytes and raw_digest(raw) == pin
                    for pin, raw in attachments.items()), _PREFIX + "_CONTEXT")
    objects = dict(zip(pins.values(), selected, strict=True))
    require(len(objects) == len(_INPUTS) and context.isdisjoint(objects), _PREFIX + "_ALIASES")
    objects.update(attachments)
    require(sum(map(len, objects.values())) <= LIMITS.bytes, _PREFIX + "_TOTAL_BYTES")

    admitted = bind_source(source).binding(binding)
    require(admitted.profile == _PROFILE and admitted.value["kind"] == "temporal"
            and admitted.value["request_digest"] == pins["selection_sha256"]
            and admitted.value["method_digest"] == pins["method_sha256"]
            and admitted.value["packet_digest"] == pins["report_sha256"], _PREFIX + "_PROFILE")
    checker, registry = build_identity(), registry_identity()
    workflow = run_workflow(source, requests={binding: selection}, attachments={
        **attachments, pins["method_sha256"]: method, pins["report_sha256"]: report,
    })
    for name, expected in (("execute", "SUCCESS"), ("verify", "VERIFICATION_COMPLETED"), ("replay", "REPLAYED")):
        require(workflow["layers"][name]["status"] == expected, _PREFIX + "_WORKFLOW", name)
    checked = workflow["evidence"]["verification"]["results"][binding]["scientific_schedule"]
    require(checked["kind"] == "temporal" and checked["report_sha256"] == pins["report_sha256"]
            and checked["selection_sha256"] == pins["selection_sha256"]
            and checked["method"]["sha256"] == pins["method_sha256"], _PREFIX + "_RESULT")
    require((checker, registry) == (build_identity(), registry_identity()), _PREFIX + "_CANDIDATE")
    workflow_raw = workflow_bytes(workflow)
    workflow_pin = raw_digest(workflow_raw)
    require(workflow_pin not in objects, _PREFIX + "_ALIASES")
    objects[workflow_pin] = workflow_raw
    files = {pin: {"path": "objects/" + pin[7:], "sha256": pin, "bytes": len(raw)} for pin, raw in objects.items()}
    _validate_inventory(files)
    return ({"format": FORMAT, **pins, _OUTPUT: workflow_pin, "context_sha256s": sorted(context),
             "binding": binding, "checker_build": checker, "registry_digest": registry, "files": files,
             "native_kernel_checked": False, "physical_qualification_established": False}, objects, checked)


def publish_temporal_schedule(source, selection, method, report, *, attachments, source_sha256, selection_sha256,
                              method_sha256, report_sha256, binding, output):
    """Check and archive one already observed report with its complete original closure."""
    output = Path(output)
    require(not output.exists() and not output.is_symlink(), _PREFIX + "_OUTPUT_EXISTS")
    pins = dict(zip(_INPUTS, (source_sha256, selection_sha256, method_sha256, report_sha256), strict=True))
    manifest, objects, _ = _build(source, selection, method, report, pins=pins, binding=binding,
                                  attachments=attachments)
    write_publication(output, MANIFEST, canonical(manifest, LIMITS), objects, manifest["files"])
    return manifest


def review_temporal_schedule_publication(path, *, publication_sha256, source_sha256, selection_sha256,
                                         method_sha256, report_sha256, binding, restricted=frozenset()):
    """Reopen and reconstruct the exact report and workflow, including adverse attempts."""
    pins = dict(zip(_INPUTS, (source_sha256, selection_sha256, method_sha256, report_sha256), strict=True))
    with open_publication(path, MANIFEST, manifest_limit=LIMITS.bytes, diagnostic_prefix=_PREFIX) as (raw, directory):
        require(raw_digest(raw) == publication_sha256, _PREFIX + "_PIN")
        manifest = fields(decode(raw, LIMITS), (
            "format", *_INPUTS, _OUTPUT, "context_sha256s", "binding", "checker_build", "registry_digest", "files",
            "native_kernel_checked", "physical_qualification_established",
        ), _PREFIX + "_FIELDS")
        require(manifest["format"] == FORMAT and manifest["binding"] == binding
                and all(_digest(pin) and manifest[name] == pin for name, pin in pins.items()), _PREFIX + "_INPUT")
        require((manifest["checker_build"], manifest["registry_digest"]) == (build_identity(), registry_identity()),
                _PREFIX + "_CANDIDATE")
        context = manifest["context_sha256s"]
        require(type(context) is list and len(context) <= _MAX_CONTEXT and all(map(_digest, context))
                and context == sorted(set(context)), _PREFIX + "_CONTEXT")
        files = manifest["files"]
        _validate_inventory(files)
        require(_digest(manifest[_OUTPUT]), _PREFIX + "_FILES")
        roster = {*pins.values(), manifest[_OUTPUT], *context}
        require(roster == files.keys() and len(roster) == len(_INPUTS) + 1 + len(context), _PREFIX + "_FILES")
        require(restricted.isdisjoint({publication_sha256, manifest["checker_build"], manifest["registry_digest"],
                                       _PROFILE, "profile:" + _PROFILE, *roster}), _PREFIX + "_RESTRICTED")
        reader = PublishedOriginals(directory, files, max_file_bytes=LIMITS.bytes, diagnostic_prefix=_PREFIX)
        source, selection, method, report = (reader[pins[name]] for name in _INPUTS)
        require(set(context) == _context_pins(selection, report, pins["method_sha256"]), _PREFIX + "_CONTEXT")
        rebuilt, _, checked = _build(source, selection, method, report, pins=pins, binding=binding,
                                     attachments={pin: reader[pin] for pin in context})
        require(canonical(rebuilt, LIMITS) == raw, _PREFIX + "_MISMATCH")
        reader.verify_remaining()
    return {"format": REVIEW, "status": "REPRODUCED", "publication_sha256": publication_sha256,
            **{name: manifest[name] for name in (*_INPUTS, _OUTPUT, "context_sha256s", "checker_build", "registry_digest")},
            "conditional_schedule": checked, "scientific_qualification_established": False}


def prepare_report_main(argv=None):
    """Derive a conditional temporal report from adopted original observations."""
    from .ast import LanguageError
    from .cli import emit, read, write_bytes_new

    parser = argparse.ArgumentParser(description=prepare_report_main.__doc__)
    for role in ("selection", "method", "observed"):
        parser.add_argument("--" + role, type=Path, required=True)
        parser.add_argument("--" + role + "-sha256", required=True)
    parser.add_argument("--attachment", type=Path, action="append", required=True)
    parser.add_argument("--output", type=Path, required=True)
    args = parser.parse_args(argv)
    code = _PREFIX + "_PREPARATION"
    try:
        require(len(args.attachment) <= _MAX_CONTEXT, code + "_CONTEXT")

        def pinned(path, pin):
            return HostOriginals(path.parent, diagnostic_prefix=code).read(
                {"path": path.name, "sha256": pin}, limit=LIMITS.bytes,
            )

        selection = pinned(args.selection, args.selection_sha256)
        method = pinned(args.method, args.method_sha256)
        trace = pinned(args.observed, args.observed_sha256)
        context = _context_pins(selection, trace, args.method_sha256)
        remaining = LIMITS.bytes - len(selection) - len(method) - len(trace)
        originals = {}
        for path in args.attachment:
            require(remaining > 0, code + "_CONTEXT")
            raw = read(path, remaining)
            pin = raw_digest(raw)
            require(pin in context and pin not in originals, code + "_CONTEXT")
            originals[pin] = raw
            remaining -= len(raw)
        require(originals.keys() == context, code + "_CONTEXT")
        report = produce_temporal_scientific_schedule(
            selection, method, trace, adopted_digest=args.selection_sha256, method_digest=args.method_sha256,
            observed_digest=args.observed_sha256, attachments=originals,
        )
        write_bytes_new(args.output, report)
        emit({"status": "CONDITIONAL_TEMPORAL_REPORT_PREPARED", "report_sha256": raw_digest(report)})
    except (VerificationError, LanguageError, OSError) as error:
        parser.exit(2, f"{error}\n")
    return 0
