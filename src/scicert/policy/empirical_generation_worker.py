"""Run the fixed, original-backed empirical verifier job inside its host cgroup."""

import argparse
from hashlib import file_digest
import os
from pathlib import Path
import sys
from time import time

from ..core.codec import canonical, decode, raw_digest
from ..core.errors import VerificationError, require
from ..core.identity import build_identity, registry_identity
from ..core.store import ContentStore
from ..evidence.geolean_handoff_common import LIMITS, MAX_ORIGINAL_BYTES, fields
from ..evidence.host_originals import HostOriginals
from ..evidence.bounded_original import _read_file
from ..evidence.published_originals import open_publication
from ..evidence.scientific_chain_handoff import NATIVE_SELECTION, SELECTION, review_handoff
from ..evidence.scientific_chain_local_replay import ScientificChainGeoLeanInstallation
from ..evidence.scientific_chain_publication import MANIFEST
from ..evidence.scientific_chain_semantic import DISCOVERY_LIMITS
from ..evidence.workload_measurement import (
    BoundHostContext, HostJob, _BOUND_ENVIRONMENT_LIMITS, _digest, _protocol,
    measure_workload_with_originals, validate_workload_report,
)
from . import empirical_generation_tree as tree
from .empirical_generation_resources import _review_full_scope_artifacts, full_scope_type_result


ENVIRONMENT = "scicert-empirical-verifier-job-environment/1"
JOB_ENTRY = "scicert.policy.empirical_generation_worker.run_empirical_verifier"
OUTPUT = "scicert-empirical-worker-output/1"
FULL_SCOPE_OUTPUT = "scicert-empirical-full-scope-worker-output/1"
_CODE = "EMPIRICAL_GENERATION_WORKER"
_CHALLENGE_BYTES = 512
_PINS = (
    "checker_build", "registry_sha256", "runner_sha256", "proof_environment_sha256", "formal_selection_sha256",
    "proof_report_sha256", "trust_sha256", "publication_sha256", "python_sha256", "scicert_checker_build",
    "scicert_registry_sha256",
)
_PATHS = ("publication", "originals", "runner", "bundle", "artifacts")
_FULL_SCOPE_PINS = (*tree.FULL_SCOPE_INPUTS, "host_selection_sha256", "type_result_sha256", "proof_environment_sha256",
                    "checker_build", "registry_sha256", "runner_sha256", "python_sha256", "scicert_checker_build",
                    "scicert_registry_sha256")
_FULL_SCOPE_PATHS = ("host_selection", "artifacts")
_FULL_SCOPE_INVOCATION = "observation-invocation.json"
_FULL_SCOPE_HANDOFF = "observed-proof-originals.json"


def validate_worker_environment(raw):
    """Decode the exact approved environment without opening its local paths."""
    code = _CODE + "_ENVIRONMENT"
    value = fields(decode(raw, _BOUND_ENVIRONMENT_LIMITS), (
        "format", *_PINS, "max_age", "replay_seconds", "paths", "bound_original_sha256s",
    ), code)
    require(value["format"] == ENVIRONMENT and all(_digest(value[key]) for key in _PINS)
            and type(value["max_age"]) is int and 0 < value["max_age"] < 2**63
            and type(value["replay_seconds"]) is int and 0 < value["replay_seconds"] <= 3600
            and value["bound_original_sha256s"] == [value["formal_selection_sha256"], value["trust_sha256"]]
            and value["formal_selection_sha256"] != value["trust_sha256"], code)
    paths = fields(value["paths"], _PATHS, code)
    require(all(type(path) is str and "\x00" not in path and Path(path).is_absolute()
                and ".." not in Path(path).parts for path in paths.values())
            and len(set(paths.values())) == len(_PATHS) and Path(paths["publication"]).name == MANIFEST,
            code + "_PATHS")
    return value


def validate_full_scope_worker_environment(raw):
    """Check the prospective full-scope environment and its exact host selection."""
    code = _CODE + "_FULL_SCOPE_ENVIRONMENT"
    value = fields(decode(raw, _BOUND_ENVIRONMENT_LIMITS), (
        "format", *_FULL_SCOPE_PINS, "paths", "bound_original_sha256s",
    ), code)
    require(value["format"] == tree.FULL_SCOPE_ENVIRONMENT and all(_digest(value[key]) for key in _FULL_SCOPE_PINS)
            and value["bound_original_sha256s"] == [value["host_selection_sha256"]], code)
    paths = fields(value["paths"], _FULL_SCOPE_PATHS, code)
    require(all(type(name) is str and "\x00" not in name and Path(name).is_absolute() and ".." not in Path(name).parts
                for name in paths.values()) and len(set(paths.values())) == len(paths), code)
    return value


def _exclusive_original(path, raw):
    with path.open("xb") as stream:
        stream.write(raw)
        stream.flush()
        os.fsync(stream.fileno())


def _check_candidate(environment):
    with Path(sys.executable).open("rb") as executable:
        python_pin = "sha256:" + file_digest(executable, "sha256").hexdigest()
    require((build_identity(), registry_identity(), python_pin) == (
        environment["scicert_checker_build"], environment["scicert_registry_sha256"], environment["python_sha256"],
    ), _CODE + "_CANDIDATE")


def run_empirical_verifier(packet, context):
    """Rebuild the selected native report from the measured packet and original custody."""
    environment = validate_worker_environment(context.environment_raw)
    _check_candidate(environment)
    selection_raw, trust_raw = context.originals
    require([raw_digest(selection_raw), raw_digest(trust_raw)] == environment["bound_original_sha256s"],
            _CODE + "_ORIGINALS")
    selected = decode(selection_raw, LIMITS)
    shared = ("publication_sha256", "proof_report_sha256", "proof_environment_sha256")
    require(type(selected) is dict and selected.get("format") in (SELECTION, NATIVE_SELECTION)
            and all(selected.get(key) == environment[key] for key in shared), _CODE + "_SELECTION")

    paths = {key: Path(value) for key, value in environment["paths"].items()}
    publication = paths["publication"]
    proof_pin = environment["proof_report_sha256"]
    artifact_path = paths["artifacts"].resolve()
    for original in (publication.parent, paths["originals"], paths["bundle"], paths["runner"]):
        original_path = original.resolve(strict=True)
        require(not artifact_path.is_relative_to(original_path) and not original_path.is_relative_to(artifact_path),
                _CODE + "_ARTIFACTS")
    require(not artifact_path.exists() or (artifact_path.is_dir() and next(artifact_path.iterdir(), None) is None),
            _CODE + "_ARTIFACTS")
    packet_pin = raw_digest(packet)
    with open_publication(publication, MANIFEST, manifest_limit=DISCOVERY_LIMITS.bytes,
                          diagnostic_prefix=_CODE) as (raw, _):
        require(raw_digest(raw) == environment["publication_sha256"], _CODE + "_PUBLICATION")
        manifest = decode(raw, DISCOVERY_LIMITS)
        require(type(manifest) is dict and type(manifest.get("roles")) is dict
                and manifest["roles"].get("packet") == packet_pin, _CODE + "_PACKET")

    store = ContentStore(paths["originals"])

    def original(pin):
        return store.get_attachment(pin, max_bytes=MAX_ORIGINAL_BYTES)

    verifier = ScientificChainGeoLeanInstallation(
        paths["runner"], environment["runner_sha256"], environment["checker_build"],
        environment["registry_sha256"], paths["bundle"], artifact_path, seconds=environment["replay_seconds"],
    )
    intake = review_handoff(
        selection_raw, adopted_digest=environment["formal_selection_sha256"], publication_path=publication,
        trust_raw=trust_raw, trust_sha256=environment["trust_sha256"], now=int(time()),
        max_age=environment["max_age"], original=original, local_verifier=verifier,
    )
    require(intake["original_roles"]["packet"] == packet_pin and intake["local_kernel_replay_established"] is True
            and intake["local_conditional_replay"]["canonical_report_sha256"] == proof_pin,
            _CODE + "_PROOF_REPORT")
    proof = store.get_attachment(proof_pin, max_bytes=LIMITS.bytes)
    require(proof == canonical(decode(proof, LIMITS), LIMITS), _CODE + "_PROOF_REPORT")
    return "COMPLETED", proof


def run_full_scope_empirical_verifier(request, context):
    """Measure the owned full-scope replay without opening a writable reward ledger."""
    from .empirical_generation_member import adjudicate_empirical_generation_member
    from .empirical_settlement_cli import _open_selected

    code = _CODE + "_FULL_SCOPE"
    environment = validate_full_scope_worker_environment(context.environment_raw)
    _check_candidate(environment)
    require(type(context.originals) is tuple and len(context.originals) == 1
            and raw_digest(context.originals[0]) == environment["host_selection_sha256"]
            and type(request) is bytes and raw_digest(request) == environment["request_sha256"], code + "_ORIGINALS")
    paths = {role: Path(path) for role, path in environment["paths"].items()}
    artifacts = paths["artifacts"]
    require(artifacts.is_dir() and artifacts.resolve(strict=True) == artifacts, code + "_ARTIFACTS")
    invocation_raw = _read_file(artifacts / _FULL_SCOPE_INVOCATION, LIMITS.bytes, code + "_INVOCATION")
    invocation = fields(decode(invocation_raw, LIMITS), ("startup_sha256", "session_nonce", "environment_sha256"),
                        code + "_INVOCATION")
    require(invocation_raw == canonical(invocation, LIMITS) and all(map(_digest, invocation.values()))
            and invocation["environment_sha256"] == raw_digest(context.environment_raw), code + "_INVOCATION")
    ledger, member, selected = _open_selected(paths["host_selection"], environment["host_selection_sha256"], read_only=True)
    replay = selected["empirical_proof_replay"]
    require(replay is not None and replay.artifacts == artifacts
            and replay.proposition_approval_sha256 == environment["proposition_approval_sha256"]
            and (replay.verifier.executable_sha256, replay.verifier.checker_sha256, replay.verifier.registry_sha256)
            == (environment["runner_sha256"], environment["checker_build"], environment["registry_sha256"]), code + "_HOST")
    result = adjudicate_empirical_generation_member(member, ledger=ledger, now=int(time()), **selected)
    checked = result.get("empirical_full_scope_replay")
    require(type(checked) is dict and all(checked.get(role) == environment[role] for role in tree.FULL_SCOPE_INPUTS)
            and checked.get("proof_environment_sha256") == environment["proof_environment_sha256"]
            and result.get("empirical_proof_request_sha256") == environment["request_sha256"]
            and result.get("training_credit_granted") is False and result.get("reward_event_consumed") is False,
            code + "_TYPE_RESULT")
    projection = full_scope_type_result(checked)
    proof_pin = raw_digest(projection)
    require(proof_pin == environment["type_result_sha256"] and _digest(checked["capture_sha256"]), code + "_TYPE_RESULT")
    store = ContentStore(artifacts)
    type_pin = store.put_attachment(canonical(checked, LIMITS))
    require(store.put_attachment(projection) == proof_pin, code + "_TYPE_RESULT")
    _exclusive_original(artifacts / _FULL_SCOPE_HANDOFF, canonical({
        "invocation_sha256": raw_digest(invocation_raw), "type_result_sha256": proof_pin,
        "proof_capture_sha256": checked["capture_sha256"], "type_receipt_sha256": type_pin,
    }, LIMITS))
    return "COMPLETED", projection


def _pinned(path, pin, limit):
    return HostOriginals(path.parent, diagnostic_prefix=_CODE).read({"path": path.name, "sha256": pin}, limit=limit)


def _measure(args, challenge):
    environment_raw = _pinned(args.environment, args.environment_sha256, _BOUND_ENVIRONMENT_LIMITS.bytes)
    document = decode(environment_raw, _BOUND_ENVIRONMENT_LIMITS)
    full_scope = type(document) is dict and document.get("format") == tree.FULL_SCOPE_ENVIRONMENT
    if full_scope:
        environment = validate_full_scope_worker_environment(environment_raw)
        host = _pinned(Path(environment["paths"]["host_selection"]), environment["host_selection_sha256"], LIMITS.bytes)
        originals = (host,)
        run = run_full_scope_empirical_verifier
        proof_pin = environment["type_result_sha256"]
        require(args.packet_sha256 == environment["request_sha256"], _CODE + "_FULL_SCOPE_REQUEST")
    else:
        environment = validate_worker_environment(environment_raw)
        store_path = Path(environment["paths"]["originals"])
        require(store_path.is_dir(), _CODE + "_ORIGINALS")
        store = ContentStore(store_path)
        originals = tuple(store.get_attachment(pin, max_bytes=LIMITS.bytes) for pin in environment["bound_original_sha256s"])
        run = run_empirical_verifier
        proof_pin = environment["proof_report_sha256"]
    context = BoundHostContext(environment_raw, originals)
    job = HostJob(run, args.environment_sha256, context)

    protocol = _pinned(args.protocol, args.protocol_sha256, LIMITS.bytes)
    plan = _protocol(protocol, args.protocol_sha256)
    require(len(plan["cases"]) == 1, _CODE + "_PROTOCOL")
    case, = plan["cases"]
    require(case["role"] == "verifier" and case["input"] == args.packet_sha256 and case["reference"] == proof_pin
            and case["implementation"] == job.identity()
            and case["sessions"] == 1 and case["warm_repetitions"] == 0, _CODE + "_PROTOCOL")
    packet = _pinned(args.packet, args.packet_sha256, DISCOVERY_LIMITS.bytes)
    if full_scope:
        artifacts = Path(environment["paths"]["artifacts"])
        require(artifacts.is_dir() and artifacts.resolve(strict=True) == artifacts and not any(artifacts.iterdir()),
                _CODE + "_FULL_SCOPE_ARTIFACTS")
        invocation = canonical({**challenge, "environment_sha256": args.environment_sha256}, LIMITS)
        _exclusive_original(artifacts / _FULL_SCOPE_INVOCATION, invocation)
    report, retained = measure_workload_with_originals(
        protocol, adopted_digest=args.protocol_sha256, jobs={case["job"]: job}, inputs={case["input"]: packet},
        maximum_output_bytes=LIMITS.bytes, maximum_total_output_bytes=LIMITS.bytes,
    )
    report_raw = canonical(report, LIMITS)
    checked = validate_workload_report(protocol, adopted_digest=args.protocol_sha256, report=report_raw)
    attempt, = checked["attempts"]
    require(attempt["status"] == "COMPLETED" and attempt["result_digest"] == proof_pin
            and retained.keys() == {proof_pin} and raw_digest(retained[proof_pin]) == proof_pin,
            _CODE + "_WORKLOAD", path=attempt["diagnostic"])
    outputs = _full_scope_terminal_originals(artifacts, invocation, environment) if full_scope else {}
    return {
        "format": FULL_SCOPE_OUTPUT if full_scope else OUTPUT,
        "terminal": {
            "format": tree.FULL_SCOPE_TERMINAL if full_scope else tree.TERMINAL, **challenge, "launcher_pid": os.getpid(),
            "workload_report_sha256": raw_digest(report_raw), "proof_report_sha256": proof_pin, **outputs,
        },
        "workload_report": report,
    }


def _full_scope_terminal_originals(artifacts, invocation, environment):
    code = _CODE + "_FULL_SCOPE_TERMINAL"
    require(_read_file(artifacts / _FULL_SCOPE_INVOCATION, LIMITS.bytes, code) == invocation, code)
    raw = _read_file(artifacts / _FULL_SCOPE_HANDOFF, LIMITS.bytes, code)
    handoff = fields(decode(raw, LIMITS), ("invocation_sha256", "type_result_sha256", *tree.FULL_SCOPE_OUTPUTS), code)
    require(raw == canonical(handoff, LIMITS) and all(map(_digest, handoff.values()))
            and handoff["invocation_sha256"] == raw_digest(invocation)
            and handoff["type_result_sha256"] == environment["type_result_sha256"], code)
    store = ContentStore(artifacts)
    _review_full_scope_artifacts(
        {**{role: environment[role] for role in tree.FULL_SCOPE_INPUTS}, **handoff},
        read=lambda pin, limit: store.get_attachment(pin, max_bytes=limit),
        implementation=tuple(environment[role] for role in ("checker_build", "registry_sha256", "runner_sha256")),
        proof_environment=environment["proof_environment_sha256"],
    )
    return {role: handoff[role] for role in tree.FULL_SCOPE_OUTPUTS}


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    for role in ("environment", "protocol", "packet"):
        parser.add_argument("--" + role, type=Path, required=True)
        parser.add_argument("--" + role + "-sha256", required=True)
    args = parser.parse_args(argv)
    try:
        raw = sys.stdin.buffer.read(_CHALLENGE_BYTES + 1)
        require(0 < len(raw) <= _CHALLENGE_BYTES, _CODE + "_CHALLENGE")
        challenge = fields(decode(raw, LIMITS), ("startup_sha256", "session_nonce"), _CODE + "_CHALLENGE")
        require(raw == canonical(challenge, LIMITS) and all(_digest(pin) for pin in challenge.values())
                and len(set(challenge.values())) == 2, _CODE + "_CHALLENGE")
        output = canonical(_measure(args, challenge), LIMITS)
        sys.stdout.buffer.write(output)
        sys.stdout.buffer.flush()
    except (OSError, VerificationError) as error:
        parser.exit(2, f"{error}\n")
    return 0


if __name__ == "__main__":
    # The measured function must retain its package identity in spawned workers.
    from scicert.policy.empirical_generation_worker import main as installed_main

    raise SystemExit(installed_main())
