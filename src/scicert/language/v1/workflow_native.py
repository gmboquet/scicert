"""Review the native proof selected for an installed composed workflow."""

import argparse
from contextlib import nullcontext
from io import BytesIO
import json
from pathlib import Path
import sys

from scicert.core.budget import Limits, without_elapsed_deadline
from scicert.core.codec import canonical, decode, raw_digest
from scicert.core.errors import VerificationError, require
from scicert.core.lean_bridge import LeanInstallation
from scicert.core.lean_cli import add_lean_options, selected_lean
from scicert.core.proof_program import reference
from scicert.core.store import ContentStore
from scicert.evidence.distribution import distribution_candidate_identity
from scicert.evidence.geolean_handoff_common import MAX_ORIGINAL_BYTES, fields, original_reader
from scicert.evidence.native_graph_originals import publish_originals_directory
from scicert.evidence.workload_measurement import _digest
from scicert.policy.trust_snapshot import read_trust_snapshot

from . import certificates, compiler
from .ast import LanguageError
from .workflow_host import ComposedWorkflowHostSelection, SELECTION_LIMITS, TRUST_BYTE_LIMIT


SELECTION = "scicert-composed-workflow-native-selection/1"
FORMAT = "scicert-composed-workflow-native-review/1"
MARKER = "composed-native-review.json"
_CODE = "COMPOSED_WORKFLOW_NATIVE"


def inspect_composed_native_review(record):
    """Project a retained conditional proof and check its declared original roles."""
    code = _CODE + "_RECORD"
    identities = ("workflow_identity", "typed_compilation_identity", "compiled_module_lock_sha256",
                  "proof_environment_sha256", "compiler_sha256")
    authority = ("external_compiler_preservation_established", "independent_installation_established",
                 "scientific_qualification_established")
    fields(record, ("format", "status", "candidate", *identities, "original_root_proof", "roles", *authority), code)
    require(record["format"] == FORMAT and record["status"] == "CHECKED_CONDITIONAL_PROOF"
            and all(_digest(record[name]) for name in identities)
            and all(record[name] is False for name in authority), code)
    candidate = distribution_candidate_identity(record["candidate"])

    mandatory_roles = {
        "source", "adopted_request", "governed_workflow", "module_lock", "host_selection", "trust",
        "native_selection", "certificate_program", "certificate_proof_request", "native_report",
        "proof_source", "proof_object",
    }
    roles = record["roles"]
    require(type(roles) is dict and mandatory_roles <= roles.keys()
            and all(type(name) is str for name in roles), code)
    dependencies = {name for name in roles.keys() - mandatory_roles if name.startswith("dependency/")}
    require(dependencies == {f"dependency/{index}" for index in range(len(dependencies))}, code)
    for name, item in roles.items():
        fields(item, ("sha256", "bytes"), code)
        require(_digest(item["sha256"]) and type(item["bytes"]) is int
                and 0 <= item["bytes"] <= MAX_ORIGINAL_BYTES, code, path=name)
        if name in mandatory_roles or name in dependencies:
            require(item["bytes"] > 0, code, path=name)
        else:
            require(name == "attachment/" + item["sha256"], code, path=name)

    proof_roles = {"source_sha256": "certificate_program", "request_sha256": "certificate_proof_request",
                   "proof_source_sha256": "proof_source", "proof_object_sha256": "proof_object"}
    proof = fields(record["original_root_proof"], (
        "root", *proof_roles, "claim_sha256", "environment_sha256", "input_audits_sha256", "compiler_sha256",
    ), code)
    reference(proof["root"], "certificate")
    require(all(proof[name] == roles[role]["sha256"] for name, role in proof_roles.items())
            and proof["environment_sha256"] == record["proof_environment_sha256"]
            and proof["compiler_sha256"] == record["compiler_sha256"]
            and _digest(proof["claim_sha256"]) and _digest(proof["input_audits_sha256"]), code)
    return {
        "format": FORMAT, "status": "RECORDED_CONDITIONAL_PROOF", "candidate": candidate,
        **{name: record[name] for name in identities}, "recorded_originals": roles, "original_root_proof": proof,
        **{name: False for name in authority}, "empirical_support_established": False,
        "external_institutional_approval_established": False, "record_only": True, "replay_performed": False,
    }


def explain_composed_native_review(record):
    """Explain the identified native proof from its inspected original record."""
    summary = inspect_composed_native_review(record)
    proof = summary["original_root_proof"]
    originals = summary["recorded_originals"]
    return "\n".join((
        "Recorded conditional native proof for a composed workflow",
        f"Source {originals['source']['sha256']}",
        f"Adopted request {originals['adopted_request']['sha256']}",
        f"Typed compilation {summary['typed_compilation_identity']}",
        f"Proof root {proof['root']['digest']}",
        f"Proof environment {proof['environment_sha256']}",
        "Empirical support, scientific qualification and institutional approval remain open.",
        "Replay with scicert-review-composed-native and the independently selected originals.",
    ))


def _selection(raw, pin):
    require(type(raw) is bytes and raw_digest(raw) == pin, _CODE + "_SELECTION")
    choice = fields(decode(raw, SELECTION_LIMITS), (
        "format", "workflow_sha256", "module_lock_sha256", "host_selection_sha256",
        "environment_sha256", "compiler_sha256",
    ), _CODE + "_SELECTION")
    require(choice["format"] == SELECTION and canonical(choice, SELECTION_LIMITS) == raw
            and all(map(_digest, (value for key, value in choice.items() if key != "format"))),
            _CODE + "_SELECTION")
    return choice


def _approved_backend(proof_backend):
    require(type(proof_backend) is LeanInstallation and proof_backend.artifact_directory is not None,
            _CODE + "_APPROVAL")


def review(source, request, workflow_raw, module_lock, selection_raw, *, dependencies=(),
           expected_selection_sha256, host_selection, proof_backend):
    """Reopen an exact governed workflow and perform a fresh, scoped certificate replay."""
    from .api import FORMAT as WORKFLOW_FORMAT, inspect_workflow, replay_workflow

    choice = _selection(selection_raw, expected_selection_sha256)
    require(type(host_selection) is ComposedWorkflowHostSelection, _CODE + "_APPROVAL")
    _approved_backend(proof_backend)
    require(type(source) is bytes and type(request) is bytes
            and type(workflow_raw) is bytes and type(module_lock) is bytes
            and choice["workflow_sha256"] == raw_digest(workflow_raw)
            and choice["module_lock_sha256"] == raw_digest(module_lock)
            and choice["host_selection_sha256"] == host_selection.sha256, _CODE + "_ORIGINALS")
    require(type(dependencies) in (tuple, list) and all(type(raw) is bytes for raw in dependencies),
            _CODE + "_DEPENDENCIES")
    dependencies = tuple(dependencies)
    binding = host_selection.bind(source, dependencies, request)
    trust = read_trust_snapshot(BytesIO(host_selection.trust_raw), error_code=_CODE + "_TRUST")
    blocked = trust.withdrawn | trust.advisories
    pins = {expected_selection_sha256, *(value for key, value in choice.items() if key != "format")}
    require(pins.isdisjoint(blocked), _CODE + "_RESTRICTED")
    environment, compiler_pin = choice["environment_sha256"], choice["compiler_sha256"]
    require(proof_backend.proof_environment.identity == environment and proof_backend.compiler_digest == compiler_pin,
            _CODE + "_BACKEND")

    workflow = compiler.decode_json(workflow_raw)
    require(type(workflow) is dict and workflow.get("format") == WORKFLOW_FORMAT, _CODE + "_WORKFLOW")
    summary = inspect_workflow(workflow)
    require(summary["profile"] == certificates.PROFILE and summary.get("recorded_host_selection") == binding
            and summary["layers"]["replay"]["status"] == "REPLAYED"
            and workflow["request"]["certificate_supplied_sha256"] == raw_digest(request), _CODE + "_WORKFLOW")
    compiled = compiler.compile_source(source, dependencies, expected_lock=module_lock)
    lock_pin = compiled["execution_plan"]["module_lock_sha256"]
    require(workflow["compiler"]["module_lock_sha256"] == lock_pin
            and compiler.canonical(workflow["evidence"]["compilation"]) == compiler.canonical(compiled), _CODE + "_COMPILATION")
    retained_certificate = workflow["evidence"]["verification"]
    require(type(retained_certificate) is dict and retained_certificate.get("format") == certificates.FORMAT,
            _CODE + "_CERTIFICATE")
    retained_evidence = retained_certificate["evidence"]
    lineage_lock = lock_pin if len(compiled["lock"]["modules"]) > 1 else None
    require(retained_evidence["lineage"].get("module_lock_sha256") == lineage_lock, _CODE + "_COMPILATION")
    program, proof_request = (canonical(retained_evidence[role]) for role in ("program", "proof_request"))
    proof_pins = {raw_digest(program), raw_digest(proof_request), lock_pin, compiled["identity"],
                  *retained_evidence["attachments"]}
    require(proof_pins.isdisjoint(blocked), _CODE + "_RESTRICTED")

    original_lock = workflow["request"].get("module_lock_original_sha256")
    require(original_lock in (None, choice["module_lock_sha256"]), _CODE + "_ORIGINAL_LOCK")
    replayed = replay_workflow(
        source, workflow, request=request, dependencies=dependencies, host_selection=host_selection,
        module_lock=module_lock if original_lock is not None else None, module_lock_sha256=original_lock,
    )
    require(replayed["layers"]["replay"]["status"] == "REPLAYED"
            and compiler.canonical(replayed) == compiler.canonical(workflow),
            _CODE + "_WORKFLOW_REPLAY",
            "Original source and adopted request must reproduce the governed workflow and its execution")

    # A cold replay builds the shared proof library before the input proof.
    limits = Limits(seconds=proof_backend.timeout) if proof_backend.timeout is not None else None
    with without_elapsed_deadline() if limits is None else nullcontext():
        fresh = certificates.replay_certificate(source, request, retained_certificate, backend="strict-lean",
                                               proof_backend=proof_backend, dependencies=dependencies, limits=limits)
    verification = fresh["verification"]
    proof = verification.get("outcome", {}).get("kernel_evidence")
    candidate = binding["candidate"]
    require(type(proof) is dict and verification.get("kernel_checked") is True
            and proof.get("accepted") is True and proof.get("per_input_kernel_proof") is True
            and proof.get("source_sha256") == raw_digest(program)
            and proof.get("request_sha256") == raw_digest(proof_request)
            and proof.get("root") == retained_evidence["proof_request"]["expected"]
            and proof.get("checker_build") == candidate["build_digest"]
            and proof.get("registry") == candidate["registry_digest"]
            and proof["proof_environment"]["manifest_sha256"] == environment
            and proof["input_command"]["compiler_sha256"] == compiler_pin, _CODE + "_PROOF")

    proof_store = ContentStore(proof_backend.artifact_directory)
    reopen = original_reader(lambda pin: proof_store.get_attachment(pin, max_bytes=MAX_ORIGINAL_BYTES),
                             blocked, prefix=_CODE)
    proof_source, proof_object = (reopen(proof[key]) for key in ("proof_source_sha256", "proof_object_sha256"))
    native_report = (json.dumps(fresh, sort_keys=True, indent=2, ensure_ascii=True, allow_nan=False) + "\n").encode("ascii")
    selected = {
        "source": source, "adopted_request": request, "governed_workflow": workflow_raw, "module_lock": module_lock,
        "host_selection": host_selection.raw, "trust": host_selection.trust_raw, "native_selection": selection_raw,
        "certificate_program": program, "certificate_proof_request": proof_request,
        "native_report": native_report, "proof_source": proof_source, "proof_object": proof_object,
        **{f"dependency/{index}": raw for index, raw in enumerate(dependencies)},
        **{f"attachment/{pin}": bytes.fromhex(encoded) for pin, encoded in fresh["evidence"]["attachments"].items()},
    }
    originals = {raw_digest(raw): raw for raw in selected.values()}
    require(originals.keys().isdisjoint(blocked), _CODE + "_RESTRICTED")
    manifest = {
        "format": FORMAT, "status": "CHECKED_CONDITIONAL_PROOF", "workflow_identity": summary["identity"],
        "candidate": candidate, "typed_compilation_identity": compiled["identity"], "compiled_module_lock_sha256": lock_pin,
        "proof_environment_sha256": environment, "compiler_sha256": compiler_pin,
        "original_root_proof": verification["outcome"]["original_root_proof"],
        "roles": {role: {"sha256": raw_digest(raw), "bytes": len(raw)} for role, raw in selected.items()},
        "external_compiler_preservation_established": False, "independent_installation_established": False,
        "scientific_qualification_established": False,
    }
    return manifest, originals


def certify(source, request, module_lock, *, expected_lock_sha256, host_selection, proof_backend, dependencies=()):
    """Run a fresh governed workflow and retain its replayed conditional proof and exact originals."""
    from .api import run_workflow
    from .modules import MAX_LOCK_BYTES

    require(type(host_selection) is ComposedWorkflowHostSelection, _CODE + "_APPROVAL")
    _approved_backend(proof_backend)
    require(type(module_lock) is bytes and 0 < len(module_lock) <= MAX_LOCK_BYTES
            and raw_digest(module_lock) == expected_lock_sha256, _CODE + "_ORIGINAL_LOCK")
    require(type(dependencies) in (tuple, list) and all(type(raw) is bytes for raw in dependencies),
            _CODE + "_DEPENDENCIES")
    dependencies = tuple(dependencies)
    workflow = run_workflow(
        source, dependencies=dependencies, request=request, host_selection=host_selection,
        module_lock=module_lock, module_lock_sha256=expected_lock_sha256,
    )
    replay = workflow["layers"]["replay"]
    require(replay["status"] == "REPLAYED", _CODE + "_FRESH_WORKFLOW",
            str(replay.get("diagnostic") or workflow["layers"].get("author")))
    workflow_raw = compiler.canonical(workflow)
    selection = canonical({
        "format": SELECTION, "workflow_sha256": raw_digest(workflow_raw), "module_lock_sha256": expected_lock_sha256,
        "host_selection_sha256": host_selection.sha256, "environment_sha256": proof_backend.proof_environment.identity,
        "compiler_sha256": proof_backend.compiler_digest,
    }, SELECTION_LIMITS)
    return review(
        source, request, workflow_raw, module_lock, selection, dependencies=dependencies,
        expected_selection_sha256=raw_digest(selection), host_selection=host_selection, proof_backend=proof_backend,
    )


def main(argv=None):
    from .api import certify_composed_workflow, review_composed_native_workflow
    from .cli import read, read_selected_module_lock

    parser = argparse.ArgumentParser(description=__doc__)
    for role in ("source", "request", "module-lock", "host-selection", "trust", "output"):
        parser.add_argument("--" + role, required=True, type=Path)
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--fresh", action="store_true", help="execute and certify the selected original study")
    mode.add_argument("--workflow", type=Path, help="independently selected retained workflow to replay")
    parser.add_argument("--module-lock-sha256", help="independent digest of the module lock for a fresh study")
    parser.add_argument("--native-selection", type=Path)
    parser.add_argument("--native-selection-sha256")
    parser.add_argument("--dependency", action="append", default=[], type=Path)
    parser.add_argument("--host-selection-sha256", required=True)
    parser.add_argument("--evaluation-time", required=True, type=int)
    parser.add_argument("--max-age", required=True, type=int)
    add_lean_options(parser, default_timeout=None)
    args = parser.parse_args(argv)

    try:
        if args.fresh:
            require(args.module_lock_sha256 is not None and args.native_selection is None
                    and args.native_selection_sha256 is None, _CODE + "_MODE")
            module_lock = read_selected_module_lock(args.module_lock, args.module_lock_sha256)
        else:
            require(args.native_selection is not None and args.native_selection_sha256 is not None
                    and args.module_lock_sha256 is None, _CODE + "_MODE")
            selected = read(args.native_selection, SELECTION_LIMITS.bytes)
            _selection(selected, args.native_selection_sha256)
            module_lock = read(args.module_lock)
        host = ComposedWorkflowHostSelection(read(args.host_selection, SELECTION_LIMITS.bytes),
                                             args.host_selection_sha256, read(args.trust, TRUST_BYTE_LIMIT),
                                             args.evaluation_time, args.max_age)
        require(args.lean is not None and args.proof_store is not None, _CODE + "_BACKEND")
        source, request = read(args.source), read(args.request)
        options = dict(dependencies=tuple(read(path) for path in args.dependency),
                       host_selection=host, proof_backend=selected_lean(args))
        if args.fresh:
            manifest, originals = certify_composed_workflow(
                source, request, module_lock, expected_lock_sha256=args.module_lock_sha256, **options,
            )
        else:
            manifest, originals = review_composed_native_workflow(
                source, request, read(args.workflow), module_lock, selected,
                expected_selection_sha256=args.native_selection_sha256, **options,
            )
        marker = canonical(manifest)
        publish_originals_directory(args.output, MARKER, marker, originals)
    except (OSError, VerificationError, LanguageError, ValueError, KeyError, TypeError) as error:
        print(str(error), file=sys.stderr)
        return 2
    print(raw_digest(marker))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
