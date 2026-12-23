"""Public scientific-source commands for the experimental 1.0 implementation."""
from __future__ import annotations

import argparse
from contextlib import contextmanager
from dataclasses import asdict
from fractions import Fraction
import json
import os
from pathlib import Path
import sys
import tempfile

from scicert.core.errors import VerificationError
from scicert.core.lean_cli import add_lean_options, selected_lean
from .exact_wire import format_rational
from .ast import LanguageError, export
from .parser import parse
from .compiler import (MAX_WIRE_BYTES, canonical, capabilities, compile_source, decode_value,
                       replay_source, run_compiled, run_source, validate_compilation)
from .execution_refusal import FORMAT as REFUSAL_FORMAT, publication_failure, validate as validate_refusal
from .runtime import Limits
from .research_record import ACTIVE, note_originals, note_origin, note_result, record_command


def read(path, limit=MAX_WIRE_BYTES):
    with Path(path).open("rb") as stream:
        raw = stream.read(limit + 1)
    if len(raw) > limit:
        raise LanguageError("BYTE_LIMIT", f"input exceeds {limit} bytes")
    note_origin("file-origin", raw, slot=Path(path).name)
    return raw


def read_selected_module_lock(path, expected_digest, *, prefix=""):
    if (path is None) != (expected_digest is None):
        raise LanguageError("MODULE_LOCK_SELECTION",
                            f"Supply both --{prefix}module-lock and --{prefix}module-lock-sha256")
    if path is None:
        return None
    from .modules import MAX_LOCK_BYTES, source_digest

    original = read(path, MAX_LOCK_BYTES)
    if source_digest(original) != expected_digest:
        raise LanguageError("MODULE_LOCK_SELECTION", "Original module lock differs from the approved digest")
    return original


def proof_decision(args):
    """Read the adopted decision task and its paired recorded assessment."""
    flags = (args.decision_task, args.decision_task_digest, args.decision_assessment)
    if all(value is None for value in flags):
        return None
    if any(value is None for value in flags):
        raise LanguageError("READING_DECISION_INPUTS",
                            "Supply --decision-task, --decision-task-digest and --decision-assessment together")
    from scicert.core.codec import decode, raw_digest
    from scicert.policy.identification_reward import CLASSIFICATIONS, LIMITS
    from .joint_identification_replay import paired_assessment_status

    task = read(args.decision_task, LIMITS.bytes)
    if raw_digest(task) != args.decision_task_digest:
        raise LanguageError("READING_DECISION_TASK_DIGEST", "The decision task differs from its adopted digest")
    document = decode(task, LIMITS)
    if type(document) is not dict or type(document.get("format")) is not str or document["format"] not in CLASSIFICATIONS:
        raise LanguageError("READING_DECISION_TASK", "Expected a registered classification decision task")
    assessment = decode(read(args.decision_assessment))
    if paired_assessment_status(assessment) is None:
        raise LanguageError("READING_DECISION_ASSESSMENT",
                            "Both arms require an answer and a criterion boolean. Supply two exact utilities, "
                            "or two null utilities with both criteria false for an unassessable decision")
    return task, assessment


def json_document(raw):
    def pairs(items):
        result = {}
        for k, v in items:
            if k in result:
                raise LanguageError("DUPLICATE_JSON_FIELD", k)
            result[k] = v
        return result
    def no_float(value):
        raise LanguageError("EXACT_INPUT_REQUIRED", f"use an exact tagged rational instead of {value}")
    try:
        return json.loads(raw, object_pairs_hook=pairs, parse_float=no_float, parse_constant=no_float)
    except (json.JSONDecodeError, UnicodeDecodeError, RecursionError, ValueError) as error:
        if isinstance(error, LanguageError):
            raise
        raise LanguageError("INVALID_JSON", str(error)) from None


def _json_output(value, *, compact_if_needed):
    """Preserve pretty JSON when possible. Count the actual UTF-8 bytes."""
    raw = (json.dumps(value, indent=2, sort_keys=True, ensure_ascii=False, allow_nan=False) + "\n").encode("utf-8")
    if compact_if_needed and len(raw) > MAX_WIRE_BYTES:
        raw = canonical(value)
    if len(raw) > MAX_WIRE_BYTES:
        raise LanguageError("OUTPUT_RESOURCE_LIMIT", "output exceeds host byte budget")
    return raw


def write_new(path, value, *, compact_if_needed=False):
    """Publish complete output without replacing an existing record."""
    write_bytes_new(path, _json_output(value, compact_if_needed=compact_if_needed))


def _write_complete(stream, payload):
    """A buffered write can fail on flush even after accepting all bytes."""
    try:
        if stream.write(payload) != len(payload):
            raise OSError("short write while publishing output")
        stream.flush()
    except LanguageError:
        raise
    except ValueError as exc:
        raise OSError("output stream closed or unable to encode the record") from exc


def _stdout_bytes(raw):
    stream = getattr(sys.stdout, "buffer", None)
    if stream is None:  # Text-only callers such as redirect_stdout.
        _write_complete(sys.stdout, raw.decode("utf-8"))
    else:
        _write_complete(stream, raw)


def _publish_execution(receipt, *, meter, path=None):
    """Keep the original attempt even when the destination refuses a write."""
    stage = "cli_encoding"
    try:
        raw = _json_output(receipt, compact_if_needed=True)
        if path is not None:
            stage = "file_publication"
            write_bytes_new(path, raw)
        stage = "stdout"
        _stdout_bytes(raw)
    except (LanguageError, OSError) as error:
        code = error.code if isinstance(error, LanguageError) else "IO_ERROR"
        # Keep an earlier intrinsic refusal intact. A later output failure
        # must not erase the first failing stage or its work counters.
        terminal = (receipt if receipt["format"] == REFUSAL_FORMAT
                    else publication_failure(receipt, meter, stage, code))
        try:
            note_result(terminal, "execution")
        except (LanguageError, OSError):
            # The record store may be on the same full volume. Stderr is
            # independent and still needs the original diagnostic.
            pass
        error.terminal = terminal
        raise
    # The atomic file may exist even if the later stdout write failed.
    # Never replace it or record successful publication before both finish.
    note_result(receipt, "execution" if path is not None else "result")
    return 0 if receipt["outcome"] == "SUCCESS" else 1


def write_bytes_new(path, raw):
    if len(raw) > MAX_WIRE_BYTES:
        raise LanguageError("OUTPUT_RESOURCE_LIMIT", "output exceeds host byte budget")
    path = Path(path)
    path.parent.mkdir(parents=True, exist_ok=True)
    name = None
    try:
        with tempfile.NamedTemporaryFile(dir=path.parent, prefix=".scicert-", delete=False) as stream:
            name = stream.name
            _write_complete(stream, raw)
            os.fsync(stream.fileno())
        os.link(name, path)
    except FileExistsError:
        raise LanguageError("OUTPUT_EXISTS", f"choose a new output path: {path}") from None
    finally:
        if name:
            Path(name).unlink(missing_ok=True)


class SingleInput(argparse.Action):
    def __call__(self, parser, namespace, values, option_string=None):
        if getattr(namespace, self.dest, None) is not None:
            parser.error(f"Supply {option_string} only once")
        setattr(namespace, self.dest, values)


class CommandParser(argparse.ArgumentParser):
    """Route command-line usage failures through the JSON diagnostic channel."""

    def error(self, message):
        raise LanguageError("CLI_USAGE", message)


def emit(value, *, stream=None):
    """Emit stable JSON without host-dependent formatting or nonfinite values."""
    rendered = json.dumps(value, indent=2, sort_keys=True, ensure_ascii=False, allow_nan=False) + "\n"
    note_result(value, "diagnostic" if stream is sys.stderr else "result")
    (sys.stdout if stream is None else stream).write(rendered)


def decode_record(raw, *, diagnostic_formats=()):
    """Decode a supported record without treating its retained verdict as fresh evidence."""
    try:
        record = json_document(raw)
    except LanguageError as error:
        if error.code != "EXACT_INPUT_REQUIRED":
            raise
        # Native verifier diagnostics include elapsed wall time. They are not
        # scientific input values or replay authority.
        from .certificates import decode_artifact, decode_diagnostic_document
        from .df01_certificate import FORMAT as relativity_certificate
        from .df01_publication import CERTIFICATE as published_certificate
        record = decode_diagnostic_document(raw)
        if type(record) is not dict or record.get("format") not in (
            relativity_certificate, published_certificate, *diagnostic_formats,
        ):
            record = decode_artifact(record)
    if not isinstance(record, dict):
        raise LanguageError("RECEIPT_FORMAT", "expected a typed-source, execution or certificate record")
    return record


SCIENTIFIC_INSPECTION_FORMAT = "scicert-language-scientific-inspection/1"
SCIENTIFIC_VERIFICATION_FORMAT = "scicert-language-scientific-verification/1"


def scientific_exit(record):
    """Translate a retained scientific decision, never its authority, to an exit."""
    status = record.get("host_verification_status")
    if status == "HOST_VERIFIED":
        return 0
    if status in {"OPEN", "RESOURCE_LIMIT"}:
        return 3
    if status == "REJECTED":
        # The record is complete; this exit reports the scientific decision.
        return 1
    raise LanguageError("RECEIPT_FORMAT", "malformed scientific host verification status")


def workflow_exit(record):
    """Separate adverse scientific findings from malformed evidence and open claims."""
    if record["status"] == "REJECTED":
        layers = record["layers"]
        if (layers["verify"]["status"] == "VERIFICATION_COMPLETED"
                and layers["verify"]["verdict"] == "REJECTED"
                and all(layers[name]["verdict"] != "REJECTED" for name in ("author", "admit", "compile", "execute"))):
            return 1
        return 2
    if record["status"] == "EXECUTION_FAILED":
        return 1
    if record["status"] != "COMPLETED" or record["layers"]["replay"]["status"] != "REPLAYED":
        return 3 if record["status"] == "UNSUPPORTED" else 2
    if record["profile"] != "exact-computation/1" and record["layers"]["verify"]["verdict"] != "ESTABLISHED":
        return 3
    return 0


def record_exit(record):
    if record["format"] == REFUSAL_FORMAT:
        return 1
    if record["format"] == "scicert-source-execution/1":
        return 0 if record.get("outcome") == "SUCCESS" else 1
    if record["format"] == "scicert-language-certificate/1":
        verification = record.get("verification", {})
        if not isinstance(verification, dict):
            raise LanguageError("RECEIPT_FORMAT", "malformed certificate verification record")
        return 0 if verification.get("status") in {"ACCEPTED", "ESTABLISHED"} else 3
    if record["format"] == SCIENTIFIC_INSPECTION_FORMAT:
        if record.get("admission_status") != "ADMITTED" or record.get("host_verification_status") != "NOT_PERFORMED":
            raise LanguageError("RECEIPT_FORMAT", "malformed scientific inspection status")
        return 0
    if record["format"] == SCIENTIFIC_VERIFICATION_FORMAT:
        return scientific_exit(record)
    return 0


def scientific_bindings(binding):
    return [{
        "name": item.name, "category": item.category, "profile": item.profile,
        "language_source_sha256": item.language_source_sha256,
    } for item in binding.bindings]


def scientific_declarations(binding):
    declarations = binding.declarations
    return {identifier: asdict(declarations[identifier]) for identifier in sorted(declarations)}


def scientific_inspection(binding):
    return {
        "format": SCIENTIFIC_INSPECTION_FORMAT,
        "source_sha256": binding.source_sha256,
        **({"module_lock_sha256": binding.module_lock_sha256} if binding.module_lock_sha256 else {}),
        "module": binding.module,
        "version": binding.version,
        "bindings": scientific_bindings(binding),
        "declarations": scientific_declarations(binding),
        "context_identity": binding.context.identity,
        "obligations": list(binding.obligations),
        "authority": binding.authority,
        "admission_status": "ADMITTED",
        "execution_status": "HOST_BINDING_EVALUATION_COMPLETED",
        "host_verification_status": "NOT_PERFORMED",
        "native_proof_status": "NOT_ESTABLISHED",
        "empirical_status": "NOT_EVALUATED",
        "qualification_status": "NOT_QUALIFIED",
    }


def scientific_json(value):
    """Encode exact host rational results without converting them to floats."""
    if isinstance(value, Fraction):
        return format_rational(value)
    if value is None or type(value) in {bool, int, str}:
        return value
    if type(value) in {list, tuple}:
        return [scientific_json(item) for item in value]
    if type(value) is dict:
        return {key: scientific_json(item) for key, item in value.items()}
    raise LanguageError("SCIENTIFIC_VERIFICATION_RESULT", f"non-JSON host result: {type(value).__name__}")


def scientific_verification(binding, result):
    """Add explicit aggregate CLI status while retaining every host result."""
    states = []
    empirical = []
    for item in binding.bindings:
        checked = result["results"][item.name]
        status = checked.get("status")
        if status in {"OPEN", "RESOURCE_LIMIT", "REJECTED", "BOUND_VERIFIED", "LOCAL_DECISION_VERIFIED"}:
            states.append(status)
        elif item.category == "observation" and type(checked.get("empirical_agreement")) is bool:
            # Observation witnesses intentionally have no top-level status.
            states.append("HOST_VERIFIED")
        else:
            raise LanguageError("SCIENTIFIC_VERIFICATION_RESULT", "unknown admitted binding verification result")
        if "empirical_decision" in checked:
            empirical.append(checked["empirical_decision"])
        if "empirical_agreement" in checked:
            empirical.append(checked["empirical_agreement"])
    if "REJECTED" in states:
        host_status = "REJECTED"
    elif "RESOURCE_LIMIT" in states:
        host_status = "RESOURCE_LIMIT"
    elif "OPEN" in states:
        host_status = "OPEN"
    else:
        host_status = "HOST_VERIFIED"
    if "REJECTED" in empirical:
        empirical_status = "REJECTED"
    elif False in empirical:
        empirical_status = "DISAGREEMENT_OBSERVED"
    elif empirical:
        empirical_status = "EVALUATED"
    else:
        empirical_status = "NOT_EVALUATED"
    return scientific_json({
        **result,
        "bindings": scientific_bindings(binding),
        "admission_status": "ADMITTED",
        "execution_status": "HOST_BINDING_EVALUATION_COMPLETED",
        "host_verification_status": host_status,
        "native_proof_status": "NOT_ESTABLISHED",
        "empirical_status": empirical_status,
        "qualification_status": "NOT_QUALIFIED",
    })


def scientific_attachments(paths, *, total_limit=None):
    from scicert.core.codec import raw_digest
    attachments = {}
    for path in paths:
        raw = read(path, min(MAX_WIRE_BYTES, total_limit)) if total_limit is not None else read(path)
        if total_limit is not None:
            total_limit -= len(raw)
        identity = raw_digest(raw)
        if identity in attachments:
            raise LanguageError("SCIENTIFIC_ATTACHMENT_DUPLICATE", f"duplicate attachment content: {identity}")
        attachments[identity] = raw
    return attachments


def _named_scientific_requests(options, *, label):
    selected = {}
    for option in options:
        name, separator, value = option.partition("=")
        if not separator or not name or not value or name != name.strip():
            raise LanguageError("SCIENTIFIC_VERIFICATION_REQUEST", f"request must have the form BINDING={label}")
        if name in selected:
            raise LanguageError("SCIENTIFIC_VERIFICATION_REQUEST", f"duplicate request for binding {name}")
        selected[name] = value
    return selected


def scientific_requests(options):
    return {name: read(path) for name, path in _named_scientific_requests(options, label="PATH").items()}


def package_options(args):
    options = {}
    if bool(args.source_package) != bool(args.package_root):
        raise LanguageError("SOURCE_PACKAGE_INPUTS", "supply --source-package and --package-root together")
    if args.source_package:
        from .modules import MAX_LOCK_BYTES, MAX_MODULES
        from .source_package import load_source_package
        if len(args.source_package) > MAX_MODULES:
            raise LanguageError("MODULE_RESOURCE_LIMIT", "too many source packages")
        options["source_packages"] = [
            load_source_package(read(path, MAX_LOCK_BYTES), expected_digest=pin, search_roots=args.package_root)
            for path, pin in args.source_package
        ]
    if args.package_policy:
        from .package_policy import load_package_policy
        if not args.package_trust:
            raise LanguageError("SOURCE_PACKAGE_TRUST", "supply --package-trust with --package-policy")
        materials = scientific_attachments(args.package_material)
        for library in options.get("source_packages", ()):
            materials[library.expected_digest] = library.manifest
        options["source_package_policy"] = load_package_policy(
            args.package_policy, args.package_trust, materials, read=read)
    elif args.package_trust or args.package_material:
        raise LanguageError("SOURCE_PACKAGE_POLICY", "select --package-policy when supplying trust or review artifacts")
    return options


def composed_host_selection(args):
    flags = (args.host_selection, args.host_selection_sha256, args.host_trust_snapshot,
             args.host_evaluation_time, args.host_trust_max_age)
    if all(value is None for value in flags):
        return None
    if any(value is None for value in flags):
        raise LanguageError("COMPOSED_WORKFLOW_HOST_SELECTION",
                            "Supply the host selection, its digest, trust snapshot, evaluation time and trust maximum age")
    from .workflow_host import ComposedWorkflowHostSelection, SELECTION_LIMITS, TRUST_BYTE_LIMIT

    return ComposedWorkflowHostSelection(
        read(args.host_selection, SELECTION_LIMITS.bytes), args.host_selection_sha256,
        read(args.host_trust_snapshot, TRUST_BYTE_LIMIT), args.host_evaluation_time, args.host_trust_max_age,
    )


def workflow_proof_backend(args):
    selected = (
        args.lean_dependencies, args.proof_store, args.proof_environment_root, args.proof_environment_manifest,
        args.proof_environment_digest, args.owned_library, args.owned_library_digest, args.lean_timeout,
    )
    if args.lean is None:
        if any(value is not None for value in selected):
            raise LanguageError("WORKFLOW_NATIVE_BACKEND", "Select --lean when supplying workflow proof options")
        return None
    if args.lean_timeout is None:
        args.lean_timeout = 60
    return selected_lean(args)


_TRACE_COMMANDS = {
    "trace-run": "start a pure computation with ordered trace segments",
    "trace-resume": "reconstruct a selected prefix and continue under the original limits",
    "trace-replay": "reconstruct a complete trace against an independently selected manifest",
}


def _trace_digest(value):
    import re
    if not re.fullmatch(r"sha256:[0-9a-f]{64}", value):
        raise argparse.ArgumentTypeError("select an independent sha256 digest with 64 lowercase hex digits")
    return value


def _graph_parser(sub, name, summary):
    command = sub.add_parser(name, help=summary, description=summary)
    command.add_argument("source", type=Path)
    command.add_argument("--dependency", type=Path, action="append", default=[])
    command.add_argument("--binding", action=SingleInput)
    command.add_argument("--json", action="store_true")
    command.add_argument("--output", type=Path, action=SingleInput)
    return command


def _graph_parsers(sub, summaries):
    for name in ("estimate", "cycle"):
        command = _graph_parser(sub, name, summaries[name])
        command.add_argument("--replay", action=SingleInput, type=Path, metavar="FILE")
    simulation = _graph_parser(sub, "simulate", summaries["simulate"])
    simulation.add_argument("--trace-directory", type=Path, action=SingleInput)
    mode = simulation.add_mutually_exclusive_group()
    mode.add_argument("--resume", action=SingleInput, type=_trace_digest, metavar="SHA256")
    mode.add_argument("--replay", action=SingleInput, type=Path, metavar="FILE")
    simulation.add_argument("--pause-after", type=int, action=SingleInput, metavar="N")
    simulation.add_argument("--segment-size", type=int, action=SingleInput, metavar="N")


def _graph_failure(failure):
    span = failure["span"]
    return f"Line {span['line']}, column {span['column']}  {failure['code']}  {failure['message']}"


def _graph_heading(report):
    cost = report["cost"]
    lines = [f"{report['status']}  {report['binding']}  {report['identity']}",
             f"Work used  {cost['work']} of {cost['limit']}"]
    if report["status"] == "REFUSED" and report.get("failure"):
        lines.append(_graph_failure(report["failure"]))
    return lines


def _cycle_text(report):
    lines = _graph_heading(report)
    for name in ("baseline", "revised"):
        arm = report["arms"].get(name)
        if arm is None:
            continue
        cost = arm["cost"]
        decision = {True: "true", False: "false", None: "unresolved"}[arm["decision"]]
        lines.append(f"{name.capitalize()}  {arm['status']}  decision {decision}")
        lines.append(f"  Work {cost['work']} of {cost['limit']}  memory {cost['memory']} of {cost['memory_limit']}")
        if arm.get("failure"):
            lines.append("  " + _graph_failure(arm["failure"]))
        for key, value in sorted(arm["predictions"].items()):
            lines.append(f"  {key}  {json.dumps(value, sort_keys=True, ensure_ascii=False)}")
    if report.get("diagnosis"):
        diagnosis = report["diagnosis"]
        lines.extend((f"Reason  {diagnosis['reason']}", f"Next  {diagnosis['next']}"))
    lines.append("Scenario only. Held observations and independent scores remain sealed.")
    return ("\n".join(lines) + "\n").encode("utf-8")


def _estimate_text(report):
    lines = _graph_heading(report)
    if report["status"] != "REFUSED":
        for model in report["models"]:
            lines.append(f"Model {model['name']}  {model['status']}  "
                         f"{model['remaining']} remaining, {model['excluded']} excluded, "
                         f"{model['evaluations']} evaluations")
        lines.append({
            "RETAINED": "Remaining alternatives are conditional on the declared domain and fit evidence.",
            "EMPTY": "All alternatives in the declared search were excluded under the stated assumptions.",
            "TRUNCATED": "A search limit was reached. Keep unexamined alternatives open.",
            "INCONCLUSIVE": "The available evidence leaves the comparison unresolved.",
        }[report["status"]])
        lines.append("Use --json for the search record. Held observations are reserved for assessment.")
    return ("\n".join(lines) + "\n").encode("utf-8")


def _simulation_text(report):
    status = report["status"]
    lines = _graph_heading(report)
    if status == "PAUSED":
        checkpoint = report["checkpoint"]
        pin = checkpoint["identity"] if isinstance(checkpoint, dict) else checkpoint
        lines.append(f"Resume from the same sources, directory and segment size with --resume {pin}")
    elif status != "REFUSED":
        if report.get("reasons"):
            lines.append("Unresolved  " + ", ".join(report["reasons"]))
        for number, level in enumerate(report["levels"], 1):
            lines.append(f"Grid {number}  {level['scheme']}  step {level['step_s']} s")
            for index, path in enumerate(level["paths"], 1):
                decision = {True: "true", False: "false", None: "unresolved"}[path["decision"]]
                lines.append(f"  Path {index}  decision {decision}")
                answers = (path.get("continuous") or {}).get("answers_si", {})
                for name, value in sorted(answers.items()):
                    lines.append(f"    {name} (SI)  {json.dumps(value, sort_keys=True, ensure_ascii=False)}")
        lines.append("Conditional calculations do not establish field performance.")
    return ("\n".join(lines) + "\n").encode("utf-8")


def _graph_originals(args, *, operation, replay_code, trace_directory=None):
    from .compiler import decode_json
    from .modules import MAX_MODULES, MAX_SOURCE_BYTES

    if len(args.dependency) >= MAX_MODULES:
        raise LanguageError("MODULE_RESOURCE_LIMIT", f"Too many imported modules for one {operation}.")
    if args.output is not None:
        if args.output.exists() or args.output.is_symlink():
            raise LanguageError("OUTPUT_EXISTS", f"Choose a new receipt path for {args.output}.")
        if trace_directory is not None and args.output.resolve().is_relative_to(trace_directory.resolve()):
            raise LanguageError("CLI_USAGE", "Keep the receipt outside the trace directory.")
    receipt = None
    if args.replay is not None:
        receipt = decode_json(read(args.replay))
        if type(receipt) is not dict:
            raise LanguageError(replay_code, f"Select a complete saved {operation} receipt.")
    source = read(args.source, MAX_SOURCE_BYTES)
    dependencies = tuple(read(path, MAX_SOURCE_BYTES) for path in args.dependency)
    note_originals(source, dependencies)
    return source, dependencies, receipt


def _publish_graph(args, report, render):
    raw = _json_output(report, compact_if_needed=True)
    if args.output is not None:
        write_bytes_new(args.output, raw)
    _stdout_bytes(raw if args.json else render(report))
    note_result(report, "execution")


def _cycle_command(args):
    from .api import cycle

    source, dependencies, receipt = _graph_originals(args, operation="cycle", replay_code="CYCLE_REPLAY")
    report = cycle(source, dependencies=dependencies, binding=args.binding, receipt=receipt)
    _publish_graph(args, report, _cycle_text)
    return {"CONTRAST": 0, "INDISTINGUISHABLE": 0, "NO_CHANGE": 0,
            "OPEN": 0, "ROLLBACK": 0, "REFUSED": 1}[report["status"]]


def _estimate_command(args):
    from .api import estimate

    source, dependencies, receipt = _graph_originals(args, operation="inference", replay_code="INFERENCE_REPLAY")
    report = estimate(source, dependencies=dependencies, binding=args.binding, receipt=receipt)
    _publish_graph(args, report, _estimate_text)
    return {"RETAINED": 0, "EMPTY": 0, "TRUNCATED": 0, "INCONCLUSIVE": 0, "REFUSED": 1}[report["status"]]


def _simulate_command(args):
    from .api import simulate

    if (args.resume is not None or args.pause_after is not None) and args.trace_directory is None:
        raise LanguageError("CLI_USAGE", "Pause or resume requires --trace-directory.")
    if args.replay is not None and args.pause_after is not None:
        raise LanguageError("CLI_USAGE", "A replay must reconstruct the entire saved run.")
    if any(v is not None and v < 1 for v in (args.pause_after, args.segment_size)):
        raise LanguageError("CLI_USAGE", "Use positive segment sizes and pause counts.")
    source, dependencies, receipt = _graph_originals(args, operation="simulation", replay_code="GRAPH_REPLAY",
                                                     trace_directory=args.trace_directory)
    report = simulate(source, dependencies=dependencies, binding=args.binding, receipt=receipt,
                      directory=args.trace_directory, resume=args.resume, pause_after=args.pause_after,
                      segment_size=32 if args.segment_size is None else args.segment_size)
    _publish_graph(args, report, _simulation_text)
    return {"CONDITIONAL": 0, "INCONCLUSIVE": 0, "REFUSED": 1, "PAUSED": 3}[report["status"]]


def _trace_parsers(sub):
    discovery = sub.add_parser("trace-checkpoint", help="locate a candidate checkpoint without authorizing resume")
    discovery.add_argument("--directory", type=Path, required=True, action=SingleInput)
    discovery.add_argument("--ordered-scan", action="store_true", help="inspect an interrupted ordered scan")
    for name, description in _TRACE_COMMANDS.items():
        command = sub.add_parser(name, help=description)
        command.set_defaults(_direct_source=True)
        command.add_argument("source", type=Path)
        command.add_argument("--dependency", type=Path, action="append", default=[])
        command.add_argument("--artifact", type=Path, action=SingleInput,
                             help="use the validated compilation of these original sources")
        command.add_argument("--directory", type=Path, action=SingleInput, required=True,
                             help="private trace directory, new for trace-run")
        command.add_argument("--inputs", type=Path, action=SingleInput, help="original exact typed input map")
        command.add_argument("--binding", action=SingleInput, help="original binding (default result)")
        command.add_argument("--segment-events", type=int, action=SingleInput,
                             help="maximum events per segment (default 1024)")
        command.add_argument("--accounting", type=Path, action=SingleInput,
                             help="write reconstruction and new work to a fresh file outside the archive")
        for key, default in asdict(Limits()).items():
            command.add_argument("--" + key.replace("_", "-"), type=int, action=SingleInput,
                                 help=f"original execution limit (default {default})")
        if name == "trace-resume":
            command.add_argument("--resume", "--checkpoint", type=_trace_digest, required=True, action=SingleInput,
                                 metavar="SHA256", help="independently selected checkpoint identity")
        if name == "trace-replay":
            command.add_argument("--review-manifest", type=_trace_digest, required=True, action=SingleInput,
                                 metavar="SHA256", help="independently selected complete manifest identity")
        else:
            command.add_argument("--pause-after", type=int, action=SingleInput, metavar="N",
                                 help="pause after N newly committed segments")


def parser(*, register=None):
    from .command_registry import SUMMARIES, document_options
    from .registry import study_help

    p = CommandParser(prog="scicert language", description=__doc__)
    sub = p.add_subparsers(dest="command", required=True)
    _trace_parsers(sub)
    _graph_parsers(sub, SUMMARIES)
    project = sub.add_parser("project-tensors", help="bind a masked occurrence roster and a retained slice")
    project.add_argument("source", type=Path)
    project.add_argument("--dependency", type=Path, action="append", default=[])
    project.add_argument("--tensor-plan", type=Path, required=True, action=SingleInput)
    project.add_argument("--tensor-plan-sha256", required=True, action=SingleInput)
    project.add_argument("--selection", type=Path, required=True, action=SingleInput)
    project.add_argument("--selection-sha256", required=True, action=SingleInput)
    project.add_argument("--exposed-file", nargs=2, action="append", required=True, metavar=("SLOT", "FILE"),
                         help="previously exposed development data only")
    project.add_argument("--directory", type=Path, required=True, action=SingleInput)
    project.add_argument("--execute-inputs-sha256", action=SingleInput,
                         help="also execute using the independently selected projected input digest")
    project.add_argument("--max-stages", type=int, action=SingleInput,
                         help="enable typed Stage transitions up to this count")
    project.add_argument("--max-steps", type=int, action=SingleInput,
                         help="required cumulative step budget with --max-stages")
    project.add_argument("--review-manifest", action=SingleInput, help="reconstruct an existing projection")
    history = sub.add_parser("project-inquiry", help="project paid development journals without execution")
    history.add_argument("--inquiry-plan", type=Path, action=SingleInput, required=True)
    history.add_argument("--inquiry-plan-sha256", action=SingleInput, required=True)
    history.add_argument("--procedure", action="append", required=True)
    history.add_argument("--exposed-file", nargs=2, action="append", required=True, metavar=("SLOT", "FILE"))
    history.add_argument("--directory", type=Path, action=SingleInput, required=True)
    history.add_argument("--review-manifest", action=SingleInput)

    calibration = sub.add_parser("project-calibration", help="project exposed solver offers without execution")
    calibration.add_argument("--calibration-plan", type=Path, action=SingleInput, required=True)
    calibration.add_argument("--calibration-plan-sha256", action=SingleInput, required=True)
    calibration.add_argument("--exposed-file", nargs=2, action="append", required=True, metavar=("SLOT", "FILE"))
    calibration.add_argument("--directory", type=Path, action=SingleInput, required=True)
    calibration.add_argument("--review-manifest", action=SingleInput)

    scan = sub.add_parser("ordered-scan", help="apply one SciCert transition to aligned blocks in order")
    scan.add_argument("source", type=Path)
    scan.add_argument("--dependency", type=Path, action="append", default=[])
    scan_input = scan.add_mutually_exclusive_group(required=True)
    scan_input.add_argument("--inputs", type=Path, action=SingleInput)
    scan_input.add_argument("--tensor-plan", type=Path, action=SingleInput)
    scan_input.add_argument("--inquiry-plan", type=Path, action=SingleInput)
    scan.add_argument("--inquiry-plan-sha256", action=SingleInput)
    scan_input.add_argument("--calibration-plan", type=Path, action=SingleInput)
    scan.add_argument("--calibration-plan-sha256", action=SingleInput)
    scan.add_argument("--procedure", action="append")
    scan.add_argument("--exposed-file", nargs=2, action="append", metavar=("SLOT", "FILE"),
                      help="pinned learning or calibration journals only, never an evaluation or a held reference")
    scan.add_argument("--tensor-plan-sha256", action=SingleInput)
    scan.add_argument("--public-json", nargs=2, action="append", metavar=("SLOT", "FILE"),
                      help="exposed development document only, never a held original")
    scan.add_argument("--inputs-sha256", required=True, action=SingleInput)
    scan.add_argument("--column", action="append", required=True, help="aligned input array or record.field")
    scan.add_argument("--width", type=int, required=True, action=SingleInput)
    scan.add_argument("--max-steps", type=int, required=True, action=SingleInput, help="cumulative step limit")
    scan.add_argument("--max-blocks", type=int, required=True, action=SingleInput, help="limit across all passes")
    scan.add_argument("--directory", type=Path, required=True, action=SingleInput, help="private receipt folder")
    scan.add_argument("--checkpointed", action="store_true", help="commit a checkpoint for each scan block")
    scan.add_argument("--accounting", type=Path, action=SingleInput,
                      help="write reconstruction and new work to a fresh file outside the archive")
    scan_mode = scan.add_mutually_exclusive_group()
    scan_mode.add_argument("--review-manifest", action=SingleInput, help="reconstruct existing scan by manifest identity")
    scan_mode.add_argument("--resume", type=_trace_digest, action=SingleInput, metavar="SHA256",
                           help="resume an interrupted scan at an independently selected checkpoint")
    improve = sub.add_parser("revise", help="compare two local procedure edits on development evidence")
    improve.add_argument("source", type=Path)
    improve.add_argument("--dependency", type=Path, action="append", default=[])
    improve.add_argument("--record", type=Path, required=True, help="new private attempt directory")
    improve.add_argument("--selected", type=Path, help="require equality with a frozen local selection")
    improve.add_argument("--freeze-only", action="store_true", help="retain source without proposing edits")
    inventory = sub.add_parser("effort-inventory", help="count lexical work in the supplied source files only")
    inventory.add_argument("source", type=Path)
    inventory.add_argument("--dependency", type=Path, action="append", default=[])
    record = sub.add_parser("record", help="preserve a private attempt, original identities and automatic impact diff")
    record.add_argument("--previous", type=Path, action=SingleInput, help="prior private record directory")
    record.add_argument("folder", type=Path, help="new private directory for this attempt")
    record.add_argument("arguments", nargs=argparse.REMAINDER, help="ordinary source command with its options")
    agent = sub.add_parser("agent", help="ask a bounded, journaled authoring question about your own source")
    agent.add_argument("source", type=Path)
    agent.add_argument("action", help="discover, inspect, propose, preview or outcome")
    agent.add_argument("--journal", required=True, type=Path, action=SingleInput)
    agent.add_argument("--id", required=True, action=SingleInput)
    agent.add_argument("--limit", type=int, default=32)
    agent.add_argument("--dependency", type=Path, action="append", default=[])
    agent.add_argument("--editable", action="append", default=[])
    for flag in ("operation", "target", "site", "expression", "prediction", "adverse", "prior"):
        agent.add_argument("--" + flag, action=SingleInput)
    agent.add_argument("--write-edit", type=Path, action=SingleInput, help="write proposed source to a fresh file")
    inv = sub.add_parser("investigate", help="explore authored decisions, assumptions and alternatives without running")
    inv.add_argument("source", type=Path)
    inv.add_argument("--dependency", type=Path, action="append", default=[])
    inv.add_argument("--before", type=Path)
    inv.add_argument("--before-dependency", type=Path, action="append", default=[])
    inv.add_argument("--target")
    inv.add_argument("--development-view", type=Path,
                     help="source-bound, already exposed development coordinates only")
    inv.add_argument("--field")
    inv.add_argument("--site")
    inv.add_argument("--start", type=int)
    inv.add_argument("--end", type=int)
    inv.add_argument("--json", action="store_true")
    mode = inv.add_mutually_exclusive_group()
    mode.add_argument("--ask", default="overview")
    mode.add_argument("--interactive", action="store_true")
    mode.add_argument("--preview", type=Path, help="an edited source, without evaluating it")
    mode.add_argument("--diagnostic-view", type=Path, help="rank a frozen exposed-development sensitivity")
    sub.add_parser("packages", help="list installed scientific packages, operator names and ordered arguments")
    pack = sub.add_parser("package-manifest", help="publish the exact manifest of a scientific source library")
    pack.add_argument("module")
    pack.add_argument("version")
    pack.add_argument("--package-root", action="append", type=Path, required=True)
    pack.add_argument("--output", type=Path, required=True)
    build = sub.add_parser("package-build", help="write the installed SciCert build artifact for package review")
    build.add_argument("--output", type=Path, required=True)
    program = sub.add_parser("study", help="run one .sci program and locate failed requirements",
                             formatter_class=argparse.RawDescriptionHelpFormatter, epilog=study_help())
    program.add_argument("source", type=Path)
    add_lean_options(program, default_timeout=None)
    pack = sub.add_parser("pack-study", help="verify and embed original data in one portable .sci file")
    pack.add_argument("source", type=Path)
    pack.add_argument("--output", action=SingleInput, type=Path, required=True)
    program.add_argument("--parent", type=Path, action=SingleInput, help="previous authored source for --plan")
    program.add_argument("--dependency", dest="study_modules", type=Path, action="append", default=[],
                         help="versioned source module for the study, repeat for transitive imports")
    for prefix, scope in (("", "current"), ("parent-", "previous")):
        program.add_argument(f"--{prefix}module-lock", type=Path, action=SingleInput,
                             help=f"original lock for the {scope} graph source with --plan")
        program.add_argument(f"--{prefix}module-lock-sha256", action=SingleInput,
                             help=f"approved raw SHA-256 of the {scope} graph lock")
    prior_modules = program.add_mutually_exclusive_group()
    prior_modules.add_argument("--parent-dependency", type=Path, action="append",
                               help="original .sci module used by --plan --parent, repeat for prior imports")
    prior_modules.add_argument("--no-parent-dependencies", dest="parent_dependency", action="store_const", const=(),
                               help="do not inherit explicit --dependency modules when inspecting --parent")
    program.add_argument("--adopt-plan", type=Path, action=SingleInput,
                         help="reviewed --plan output for a study with imported equations")
    program.add_argument("--adopt-plan-sha256", action=SingleInput,
                         help="approved SHA-256 of the exact saved plan bytes")
    stage = program.add_mutually_exclusive_group()
    stage.add_argument("--develop", type=Path, action=SingleInput, help="new private directory for two bounded development transitions")
    program.add_argument("--freeze-only", action="store_true", help="retain the local development selection without attempting edits")
    program.add_argument("--selected", type=Path, action=SingleInput, help="prior frozen selection for --develop")
    program.add_argument("--original", type=Path, action=SingleInput, help="data-only native value map for a standalone typed prediction")
    stage.add_argument("--plan", action="store_true", help="show exact declarations, input roles, defaults and revision impact without reading data")
    stage.add_argument("--issue-only", action="store_true", help="freeze all forecasts without opening events or observations")
    stage.add_argument("--issued", type=Path, action=SingleInput, help="match a frozen forecast before opening field labels")
    program.add_argument("--data-root", type=Path, action=SingleInput,
                         help="read declared evidence-study inputs only from this directory during issue or assessment")
    program.add_argument("--archive-root", type=Path, action=SingleInput,
                         help="read declared archive/ forecast assets below this directory")
    program.add_argument("--journal", type=Path, action=SingleInput, help="write forecast paths, bounds and actions as JSON lines")
    program.add_argument("--receipt", action=SingleInput, type=Path, help="replay and compare a prior review")
    program.add_argument("--output", action=SingleInput, type=Path, help="save exact evidence to a new file")
    program.add_argument("--json", action="store_true", help="print the complete machine-readable review")
    proposal = program.add_mutually_exclusive_group()
    proposal.add_argument("--proposal-menu", action="store_true", help="inspect the authored finite proposal menu")
    proposal.add_argument("--propose", metavar="BINDING=MODE", action=SingleInput,
                          help="type-check one declared candidate without running the study")
    program.add_argument("--write-candidate", type=Path, action=SingleInput, help="export a proposal to a fresh source file")
    program.add_argument("--proposal-dependency", type=Path, action="append", default=[],
                         help="original pure module dependency for the proposal menu or candidate")
    for command, purpose in (
        ("predict-study", "solve and refine a balance model without observing validation data"),
        ("check-study", "check the numerical and observational claims of a scientific study"),
        ("replay-study", "recompute a prediction or study and compare the entire receipt"),
    ):
        study = sub.add_parser(command, help=purpose)
        study.add_argument("source", type=Path)
        study.add_argument("--summary", action="store_true", help="show decisions and rounded error estimates")
        study.add_argument("--output", action=SingleInput, type=Path)
        if command != "predict-study":
            study.add_argument("--data", action=SingleInput, metavar="NAME=CSV")
            study.add_argument("--forecast", action=SingleInput, type=Path)
            study.add_argument("--inputs", action=SingleInput, type=Path, help="original inputs for a registered study")
            study.add_argument("--provider", action=SingleInput, type=Path, help="the selected logic module")
        if command == "replay-study":
            study.add_argument("--receipt", action=SingleInput, type=Path, required=True)
    discovery = sub.add_parser("capabilities", help="show implemented scope and remaining obligations")
    selection = discovery.add_mutually_exclusive_group()
    selection.add_argument("--profile", action=SingleInput, help="select an exact source or proof profile")
    selection.add_argument("--command", action=SingleInput, dest="selected_command",
                           help="select one language command and all its options")
    view = discovery.add_mutually_exclusive_group()
    view.add_argument("--editor", action="store_true", help="return source vocabulary and completion metadata as JSON")
    view.add_argument("--manual", action="store_true", help="write the installed reference as Markdown to stdout")
    lock = sub.add_parser("lock-modules", help="publish a proposed lock for the exact original source and imports")
    lock.add_argument("source", type=Path)
    lock.add_argument("--dependency", type=Path, action="append", default=[], help="original local source; repeatable")
    lock.add_argument("--output", type=Path, required=True)
    grammar = sub.add_parser("grammar", help="export the packaged scientific language reference grammar")
    grammar.add_argument("--output", required=True, type=Path)
    grammar.add_argument("--expected-sha256", help="grammar digest independently selected by the host")
    exploration = sub.add_parser("explore-workflow", help="run two adopted pure source revisions on one public input")
    exploration.add_argument("protocol", type=Path)
    exploration.add_argument("--protocol-digest", required=True, help="independently adopted protocol SHA-256")
    exploration.add_argument("--first-source", type=Path, required=True)
    exploration.add_argument("--revised-source", type=Path, required=True)
    exploration.add_argument("--public-input", type=Path, required=True)
    exploration.add_argument("--receipt", type=Path, help="compare a retained report with fresh execution")
    exploration.add_argument("--output", type=Path, required=True)
    for name, help_text in (
        ("prepare-quantity-comparison", "bind a local comparison to selected reading contexts"),
        ("prepare-geolean-quantity-comparison", "render a GeoLean input for the selected comparison"),
    ):
        comparison = sub.add_parser(name, help=help_text)
        comparison.add_argument("source", type=Path)
        comparison.add_argument("--request", required=True, type=Path)
        comparison.add_argument("--request-sha256", required=True,
                                help="host-selected digest of the original comparison request")
        comparison.add_argument("--output", required=True, type=Path)
    for name, help_text in (
        ("prepare-relativity-study", "bind the original DF01 study and check the selected claim"),
        ("publish-relativity-study", "publish the original DF01 study and typed preparation"),
        ("certify-relativity-study", "check the selected original DF01 mathematical certificate"),
        ("replay-relativity-study", "reconstruct and recheck an original DF01 certificate"),
    ):
        relativity = sub.add_parser(name, help=help_text)
        certifying = name in {"certify-relativity-study", "replay-relativity-study"}
        selected_inputs = name != "prepare-relativity-study"
        relativity.add_argument("source", type=Path)
        relativity.add_argument("--logic-source", required=True, type=Path)
        relativity.add_argument("--logic-source-sha256", required=True, help="host-selected digest of the logic source")
        relativity.add_argument("--module-lock", type=Path, required=selected_inputs, help="independently selected module lock")
        relativity.add_argument("--module-lock-sha256", required=selected_inputs, help="host-selected digest of the original lock")
        relativity.add_argument("--request", type=Path, required=selected_inputs)
        relativity.add_argument("--request-sha256", required=selected_inputs)
        relativity.add_argument("--attachment", type=Path, action="append", default=[])
        relativity.add_argument("--output", required=True, type=Path)
        if certifying:
            relativity.add_argument("--proof-source", type=Path, required=True)
            relativity.add_argument("--preparation", type=Path, help="original prepare-relativity-study receipt")
            relativity.add_argument("--preparation-sha256", help="independently selected original preparation digest")
            add_lean_options(relativity)
        if name == "replay-relativity-study":
            relativity.add_argument("--receipt", type=Path, required=True)
    for name in ("certify-relativity-publication", "replay-relativity-publication"):
        published = sub.add_parser(name, help="check a selected original DF01 author publication")
        published.add_argument("publication", type=Path)
        published.add_argument("--publication-sha256", required=True, help="independent digest of the original manifest")
        published.add_argument("--proof-source", type=Path, required=True)
        published.add_argument("--output", type=Path, required=True)
        if name == "replay-relativity-publication":
            published.add_argument("--receipt", type=Path, required=True)
        add_lean_options(published)
    observed = sub.add_parser("observe-relativity-publication", help="measure a selected author publication certificate run")
    observed.add_argument("publication", type=Path)
    observed.add_argument("--runtime-policy", type=Path, required=True)
    observed.add_argument("--runtime-policy-sha256", required=True)
    observed.add_argument("--receipt", type=Path, help="original published certificate selected by replay policy")
    observed.add_argument("--output-directory", type=Path, required=True)
    add_lean_options(observed)
    observation_review = sub.add_parser(
        "review-relativity-observations", help="compare two signed observations of one author publication",
    )
    observation_review.add_argument("publication", type=Path)
    observation_review.add_argument("--selection", type=Path, required=True)
    observation_review.add_argument("--selection-sha256", required=True)
    observation_review.add_argument("--trust", type=Path, required=True)
    observation_review.add_argument("--trust-sha256", required=True)
    observation_review.add_argument("--evaluation-time", type=int, required=True)
    observation_review.add_argument("--max-age", type=int, required=True)
    observation_review.add_argument("--attachment", type=Path, action="append", required=True)
    observation_review.add_argument("--output", type=Path, required=True)
    for name, help_text in (
        ("prove-affine-intended-use", "prove an original affine intended-use bound"),
        ("prove-relativistic-frame", "check an original flat relativistic chart report"),
    ):
        native_case = sub.add_parser(name, help=help_text)
        native_case.add_argument("source", type=Path)
        native_case.add_argument("--source-sha256", required=True, help="independently selected original source digest")
        native_case.add_argument("--request", type=Path, required=True)
        native_case.add_argument("--request-sha256", required=True, help="independently selected original request digest")
        native_case.add_argument("--attachment", type=Path, action="append", required=True)
        native_case.add_argument("--binding", default="selected")
        native_case.add_argument("--proof-source", type=Path, required=True)
        native_case.add_argument("--output", type=Path, required=True)
        add_lean_options(native_case)
    worksheet = sub.add_parser("review-analytical-worksheet", help="run an adopted original rational worksheet")
    worksheet.add_argument("interpretation", type=Path)
    worksheet.add_argument("--interpretation-sha256", required=True, help="host-selected interpretation digest")
    worksheet.add_argument("--worksheet", type=Path, required=True)
    worksheet.add_argument("--native-source", type=Path, required=True)
    worksheet.add_argument("--inputs", type=Path, required=True)
    worksheet.add_argument("--inputs-sha256", required=True, help="host-selected original rational input digest")
    worksheet.add_argument("--receipt", type=Path, help="compare a retained worksheet review with fresh execution")
    worksheet.add_argument("--output", type=Path, required=True)
    from .authoring import TEMPLATES
    starter = sub.add_parser("new", help="write a study starter and list its required inputs")
    starter.add_argument("module", metavar="MODULE", nargs="?", help="qualified name for the new study")
    starter.add_argument("--list", action="store_true", help="describe each available starter without writing")
    starter.add_argument("--template", choices=tuple(TEMPLATES))
    starter.add_argument("--output", type=Path)
    starter.add_argument("--json", action="store_true", help="include machine-readable question records")
    draft = sub.add_parser("propose-composed-request", help="prepare a locked source request for independent adoption")
    draft.add_argument("source", type=Path)
    draft.add_argument("--dependency", type=Path, action="append", default=[])
    draft.add_argument("--module-lock", type=Path, required=True)
    draft.add_argument("--module-lock-sha256", required=True)
    draft.add_argument("--output", type=Path, required=True)
    host_draft = sub.add_parser("prepare-composed-host-selection", help="bind original study inputs for independent selection")
    host_draft.add_argument("source", type=Path)
    host_draft.add_argument("--dependency", type=Path, action="append", default=[])
    for name in ("request", "trust", "output"):
        host_draft.add_argument("--" + name, type=Path, required=True)
    for name in ("request-sha256", "trust-sha256"):
        host_draft.add_argument("--" + name, required=True)
    for name in ("evaluation-time", "max-age"):
        host_draft.add_argument("--" + name, type=int, required=True)
    notebook = sub.add_parser("prepare-notebook-review", help="prepare a source assessment of a selected retained notebook")
    notebook.add_argument("selection", type=Path, help="original independent notebook/build/record request")
    notebook.add_argument("--selection-sha256", required=True)
    notebook.add_argument("--module", required=True, help="qualified name for the new assessment")
    notebook.add_argument("--attachment", type=Path, required=True, action="append",
                          help="one original notebook or retained build and execution artifact")
    notebook.add_argument("--output", type=Path, required=True, help="new assessment source path")
    assessment = sub.add_parser("prepare-original-assessment", help="author a study from adopted scientific requests")
    assessment.add_argument("--route", choices=("observational", "attributed-prose"), required=True)
    assessment.add_argument("--module", required=True, help="qualified name for the new assessment")
    assessment.add_argument("--request", action="append", required=True, metavar="BINDING=PATH")
    assessment.add_argument("--request-sha256", action="append", required=True, metavar="BINDING=SHA256")
    assessment.add_argument("--output", type=Path, required=True, help="new assessment source path")
    supplied = sub.add_parser("review-supplied-result", help="review an original stored solver result and its adopted request")
    supplied.add_argument("source", type=Path, help="original stored solver result with its numerical witness")
    supplied.add_argument("--request", type=Path, required=True, help="original independently adopted solver request")
    supplied.add_argument("--selection", type=Path, required=True, help="host-selected original packet and request binding")
    supplied.add_argument("--selection-sha256", required=True)
    mode = supplied.add_mutually_exclusive_group()
    mode.add_argument("--prepare-only", action="store_true", help="prepare a readable host witness without native proof")
    mode.add_argument("--replay", nargs=2, metavar=("MANIFEST", "SHA256"),
                      help="redo a selected earlier native review from the same originals")
    supplied.add_argument("--verification-seconds", type=int, default=300)
    supplied.add_argument("--output", type=Path, required=True, help="directory for the report and original package")
    add_lean_options(supplied)
    f = sub.add_parser("format", help="print canonical source with its comments")
    f.add_argument("source", type=Path)
    i = sub.add_parser("inspect", help="emit a typed-source, execution, certificate or scientific record as JSON without executing it")
    i.add_argument("artifact", type=Path)
    i.add_argument("--record-sha256", action=SingleInput,
                   help="Inspect only the selected original bytes. Also supply --record-format.")
    i.add_argument("--record-format", action=SingleInput,
                   help="Expected versioned record format, paired with --record-sha256 for migration guidance.")
    ensemble = sub.add_parser("publish-moving-box-ensemble", help="run the selected moving-box study and retain every original")
    ensemble.add_argument("source", type=Path)
    ensemble.add_argument("--source-sha256", required=True)
    ensemble.add_argument("--request", type=Path, required=True)
    ensemble.add_argument("--request-sha256", required=True)
    ensemble.add_argument("--binding", default="selected")
    ensemble.add_argument("--attachment", type=Path, required=True, action="append")
    ensemble.add_argument("--output-directory", type=Path, required=True)
    ensemble_review = sub.add_parser("review-moving-box-ensemble", help="reproduce an independently selected original moving-box publication")
    ensemble_review.add_argument("manifest", type=Path)
    ensemble_review.add_argument("--manifest-sha256", required=True)
    ensemble_review.add_argument("--source-sha256", required=True)
    ensemble_review.add_argument("--request-sha256", required=True)
    ensemble_review.add_argument("--binding", default="selected")
    ensemble_review.add_argument("--output", type=Path, required=True)
    ensemble_proof = sub.add_parser("publish-moving-box-ensemble-proof-inputs",
                                    help="prepare exact physical and statistical proof inputs for a moving-box ensemble")
    ensemble_proof.add_argument("manifest", type=Path)
    for role in ("manifest", "source", "request"):
        ensemble_proof.add_argument(f"--{role}-sha256", required=True)
    ensemble_proof.add_argument("--binding", default="selected")
    ensemble_proof.add_argument("--history-binding", default="selected")
    ensemble_proof.add_argument("--case-source", nargs=3, metavar=("CASE", "SOURCE", "SHA256"),
                                action="append", required=True)
    ensemble_proof.add_argument("--output-directory", type=Path, required=True)
    ensemble_proof_review = sub.add_parser(
        "review-moving-box-ensemble-proof-inputs", help="reopen the selected history sources and ensemble proof request",
    )
    ensemble_proof_review.add_argument("manifest", type=Path)
    for role in ("proof-manifest", "proof-request", "ensemble-manifest", "source", "request"):
        ensemble_proof_review.add_argument(f"--{role}-sha256", required=True)
    ensemble_proof_review.add_argument("--binding", default="selected")
    ensemble_proof_review.add_argument("--history-binding", default="selected")
    ensemble_proof_review.add_argument("--case-source", nargs=2, metavar=("CASE", "SHA256"),
                                       action="append", required=True)
    ensemble_proof_review.add_argument(
        "--history-correspondence", action="store_true", help="include same-case solver and observable input scopes",
    )
    add_lean_options(ensemble_proof_review, prefix="history-")
    ensemble_proof_review.add_argument("--output", type=Path, required=True)
    intended_use = sub.add_parser("prepare-moving-box-intended-use",
                                  help="prepare a conditional stock prediction from selected original histories")
    intended_use.add_argument("request", type=Path)
    intended_use.add_argument("--request-sha256", required=True)
    intended_use.add_argument("--attachment", type=Path, required=True, action="append")
    intended_use.add_argument("--output", type=Path, required=True)
    intended_use_review = sub.add_parser("review-moving-box-intended-use",
                                       help="check original stock histories and the conditional discrepancy bound in Lean")
    for role in ("source", "request", "packet"):
        intended_use_review.add_argument("--" + role, type=Path, required=True)
        intended_use_review.add_argument("--" + role + "-sha256", required=True)
    intended_use_review.add_argument("--attachment", type=Path, required=True, action="append")
    intended_use_review.add_argument("--binding", default="selected")
    intended_use_review.add_argument("--output", type=Path, required=True)
    add_lean_options(intended_use_review)
    static_affine = sub.add_parser("review-physical-affine-static",
                                   help="certify the exact affine rows of an original clockless model in Lean")
    for role in ("source", "request"):
        static_affine.add_argument("--" + role, type=Path, required=True)
        static_affine.add_argument("--" + role + "-sha256", required=True)
    static_affine.add_argument("--binding", required=True)
    static_affine.add_argument("--output", type=Path, required=True)
    add_lean_options(static_affine)
    static_schedule = sub.add_parser("publish-static-schedule",
                                     help="solve the selected static schedule and publish original workflow evidence")
    static_schedule.add_argument("source", type=Path)
    static_schedule.add_argument("--selection", type=Path, required=True)
    static_schedule.add_argument("--method", type=Path, required=True)
    static_schedule_review = sub.add_parser("review-static-schedule",
                                            help="reproduce an independently selected static schedule publication")
    static_schedule_review.add_argument("manifest", type=Path)
    static_schedule_review.add_argument("--manifest-sha256", required=True)
    for command in (static_schedule, static_schedule_review):
        for role in ("source", "selection", "method"):
            command.add_argument("--" + role + "-sha256", required=True)
        command.add_argument("--binding", default="schedule")
    static_schedule.add_argument("--output-directory", type=Path, required=True)
    static_schedule_review.add_argument("--output", type=Path, required=True)
    temporal_schedule = sub.add_parser("publish-temporal-schedule",
                                       help="publish a temporal schedule with its selected report and originals")
    temporal_schedule.add_argument("source", type=Path)
    for role in ("selection", "method", "report"):
        temporal_schedule.add_argument("--" + role, type=Path, required=True)
    temporal_schedule.add_argument("--attachment", type=Path, action="append", required=True)
    temporal_schedule_review = sub.add_parser("review-temporal-schedule",
                                              help="reproduce an independently selected temporal schedule publication")
    temporal_schedule_review.add_argument("manifest", type=Path)
    temporal_schedule_review.add_argument("--manifest-sha256", required=True)
    for command in (temporal_schedule, temporal_schedule_review):
        for role in ("source", "selection", "method", "report"):
            command.add_argument("--" + role + "-sha256", required=True)
        command.add_argument("--binding", default="schedule")
    temporal_schedule.add_argument("--output-directory", type=Path, required=True)
    temporal_schedule_review.add_argument("--output", type=Path, required=True)
    runtime_review = sub.add_parser("review-runtime-transitions",
                                    help="reopen candidate-bound adaptive or physical runtime originals")
    for role in ("selection", "trust"):
        runtime_review.add_argument("--" + role, type=Path, required=True)
        runtime_review.add_argument("--" + role + "-sha256", required=True)
    runtime_review.add_argument("--store", type=Path, required=True)
    runtime_review.add_argument("--max-age", type=int, required=True)
    runtime_review.add_argument("--retained", type=Path)
    runtime_review.add_argument("--retained-sha256")
    runtime_review.add_argument("--output", type=Path, required=True)
    adaptive_refinement = sub.add_parser("run-adaptive-refinement",
                                         help="execute one approved compiled child from an adaptive decision cutoff")
    for role in ("selection", "trust"):
        adaptive_refinement.add_argument("--" + role, type=Path, required=True)
        adaptive_refinement.add_argument("--" + role + "-sha256", required=True)
    for role in ("store", "output"):
        adaptive_refinement.add_argument("--" + role, type=Path, required=True)
    adaptive_refinement.add_argument("--max-age", type=int, required=True)
    for name, description in (
        ("prepare-physical-dispatch-resolution", "locate a reserved apparatus intent and prepare exact signing statements"),
        ("reconcile-physical-dispatch", "reconcile an apparatus intent from separate signed outcome originals"),
    ):
        dispatch_review = sub.add_parser(name, help=description)
        for role in ("selection", "trust"):
            dispatch_review.add_argument("--" + role, type=Path, required=True)
            dispatch_review.add_argument("--" + role + "-sha256", required=True)
        for role in ("store", "journal", "output"):
            dispatch_review.add_argument("--" + role, type=Path, required=True)
        dispatch_review.add_argument("--max-age", type=int, required=True)
    for name, description in (
        ("prepare-manuscript-target", "prepare proof review from an independently adopted original manuscript target"),
        ("prepare-manuscript-kernel", "select exact original manuscript sources and required kernel comparisons"),
        ("stage-manuscript-kernel", "publish pristine original sources and verifier-owned comparison inputs"),
        ("audit-manuscript-kernel", "check and publish a selected manuscript's exact types and named axiom audits"),
    ):
        manuscript = sub.add_parser(name, help=description)
        for role in ("selection", "trust"):
            manuscript.add_argument("--" + role, type=Path, required=True)
            manuscript.add_argument("--" + role + "-sha256", required=True)
        manuscript.add_argument("--store", type=Path, required=True)
        if name in {"stage-manuscript-kernel", "audit-manuscript-kernel"}:
            manuscript.add_argument("--plan-sha256", required=True)
            manuscript.add_argument("--output-directory", type=Path, required=True)
        else:
            manuscript.add_argument("--output", type=Path, required=True)
        if name == "audit-manuscript-kernel":
            manuscript.add_argument("--publication", type=Path, required=True)
            manuscript.add_argument("--publication-sha256", required=True)
            manuscript.add_argument("--environment-root", type=Path, required=True)
            manuscript.add_argument("--environment-manifest", type=Path, required=True)
            manuscript.add_argument("--environment-sha256", required=True)
            manuscript.add_argument("--seconds", type=int, default=240)
        manuscript.add_argument("--max-age", type=int, required=True)
    staged = sub.add_parser("publish-staged-history-inputs", help="publish original staged-history proof input files")
    staged.add_argument("source", type=Path)
    staged.add_argument("--source-digest", required=True)
    staged.add_argument("--binding", required=True)
    staged.add_argument("--request", required=True, type=Path)
    staged.add_argument("--request-digest", required=True)
    staged.add_argument("--attachment", required=True, action="append", type=Path)
    staged.add_argument("--dependency", action="append", type=Path, default=[])
    staged.add_argument("--output-directory", required=True, type=Path)
    history_family = sub.add_parser("prepare-competing-history-transport",
                                    help="bind original GeoLean competing-history transport inputs")
    history_family.add_argument("adoption", type=Path)
    history_family.add_argument("--adoption-digest", required=True)
    history_family.add_argument("--attachment", required=True, action="append", type=Path)
    history_family.add_argument("--output", required=True, type=Path)
    family_inputs = sub.add_parser("publish-competing-history-proof-inputs",
                                    help="publish exact original family inputs and the requested GeoLean claim")
    family_inputs.add_argument("adoption", type=Path)
    family_inputs.add_argument("--adoption-digest", required=True)
    family_inputs.add_argument("--claim-declaration", required=True)
    family_inputs.add_argument("--attachment", required=True, action="append", type=Path)
    family_inputs.add_argument("--output-directory", required=True, type=Path)
    family_intake = sub.add_parser("intake-competing-history-geolean",
                                    help="authenticate an approved competing-history GeoLean handoff")
    family_intake.add_argument("adoption", type=Path)
    for role in ("selection", "trust"):
        family_intake.add_argument(f"--{role}", type=Path, required=True)
        family_intake.add_argument(f"--{role}-sha256", required=True)
    family_intake.add_argument("--attachment", required=True, action="append", type=Path)
    family_intake.add_argument("--evaluation-time", required=True, type=int)
    family_intake.add_argument("--max-age", required=True, type=int)
    family_intake.add_argument("--output", required=True, type=Path)
    native_commands = {
        "prepare-compilation-proof": "prepare source-bound translation evidence for formal review",
        "prove-compilation": "kernel-check original source, typed IR, exact inputs and execution for admitted profiles",
        "replay-compilation-proof": "freshly kernel-check a retained compilation proof from its originals",
    }
    for name, help_text in native_commands.items():
        native = sub.add_parser(name, help=help_text)
        native.set_defaults(_direct_source=True)
        native.add_argument("source", type=Path)
        native.add_argument("--output", required=True, type=Path)
        if name != "prepare-compilation-proof":
            native.add_argument("--proof-source", required=True, type=Path, help="fresh .lean path for the generated theorem")
        native.add_argument("--dependency", type=Path, action="append", default=[],
                            help="original source of a module in the independently locked graph")
        native.add_argument("--module-lock", type=Path, help="independently selected module lock JSON")
        native.add_argument("--module-lock-sha256", help="approved raw digest of the original module lock")
        native.add_argument("--inputs", type=Path, help="JSON map of independently supplied exact input values")
        if name == "replay-compilation-proof":
            native.add_argument("--receipt", required=True, type=Path)
        if name != "prepare-compilation-proof":
            add_lean_options(native)
    for name, help_text in (
        ("review-affine-compilation", "replay an independently approved affine call audit"),
        ("review-affine-pipeline", "replay an independently approved affine pipeline audit"),
        ("review-closed-array-compilation", "replay an independently approved closed array compilation audit"),
        ("review-selected-compilation", "replay an independently approved original compilation and its inputs"),
    ):
        compilation_review = sub.add_parser(name, help=help_text)
        compilation_review.add_argument("selection", type=Path)
        compilation_review.add_argument("--selection-sha256", required=True)
        compilation_review.add_argument("--trust", type=Path, required=True)
        compilation_review.add_argument("--trust-sha256", required=True)
        compilation_review.add_argument("--receipt", type=Path, required=True)
        compilation_review.add_argument("--attachment", type=Path, action="append", required=True)
        compilation_review.add_argument("--evaluation-time", type=int, required=True)
        compilation_review.add_argument("--max-age", type=int, required=True)
        compilation_review.add_argument("--output", type=Path, required=True)
        compilation_review.add_argument("--proof-source", type=Path, required=True)
        add_lean_options(compilation_review)
    for name in ("prove-qubit-claim", "replay-qubit-claim"):
        qubit = sub.add_parser(name, help="freshly prove an exact ideal qubit probability claim")
        qubit.add_argument("source", type=Path)
        qubit.add_argument("--source-digest", required=True, help="independently adopted source SHA-256")
        qubit.add_argument("--proof-source", required=True, type=Path, help="fresh .lean path")
        qubit.add_argument("--output", required=True, type=Path, help="fresh JSON receipt")
        if name == "replay-qubit-claim":
            qubit.add_argument("--receipt", required=True, type=Path)
        add_lean_options(qubit)
    shots = sub.add_parser("verify-qubit-shots", help="check the signed shot accounting for a fixed qubit experiment")
    shots.add_argument("source", type=Path)
    for name in ("plan", "log", "attestation", "signature", "trust-snapshot", "output"):
        shots.add_argument(f"--{name}", required=True, type=Path)
    shots.add_argument("--plan-digest", required=True, help="independently adopted shot plan SHA-256")
    shots.add_argument("--preparation-evidence", type=Path, help="signed reset trace and review for version 3 or 4 plans")
    shots.add_argument("--independence-evidence", type=Path, help="signed design and review for a version 4 plan")
    shots.add_argument("--evaluation-time", required=True, type=int)
    shots.add_argument("--max-age", required=True, type=int)
    field = sub.add_parser("prove-physical-field", help="kernel-check a sparse polynomial solution of the admitted heat equation")
    field.set_defaults(_direct_source=True)
    field.add_argument("source", type=Path)
    field.add_argument("--request", type=Path, required=True, help="independent original field request")
    field.add_argument("--candidate", type=Path, required=True, help="original dimensioned polynomial field")
    field.add_argument("--proof-source", type=Path, required=True, help="fresh .lean file for the generated theorem")
    field.add_argument("--output", type=Path, required=True, help="fresh JSON receipt")
    add_lean_options(field)
    for command, description in [
        ("prove-moving-grid-transfer", "prove original rectangular-grid overlap, remapped values and inventory"),
        ("prove-joint-identification", "prove the target values consistent with the original joint measurements"),
        ("prove-proxy-calibration", "prove the input ranges compatible with each registered calibrated reading"),
        ("prove-stratigraphic-posterior", "replay calibrated posterior integrals and normalization in GeoLean"),
    ]:
        proof = sub.add_parser(command, help=description)
        proof.set_defaults(_direct_source=True)
        proof.add_argument("source", type=Path)
        proof.add_argument("--binding", required=True)
        proof.add_argument("--request", required=True, type=Path)
        proof.add_argument("--request-digest", required=True, help="independently adopted request SHA-256")
        proof.add_argument("--attachment", required=True, type=Path, action="append", help="original evidence file")
        proof.add_argument("--proof-source", required=True, type=Path)
        proof.add_argument("--output", required=True, type=Path)
        if command in {"prove-joint-identification", "prove-proxy-calibration", "prove-stratigraphic-posterior"}:
            proof.add_argument("--dependency", type=Path, action="append", default=[])
            proof.add_argument("--replay-receipt", type=Path, help="freshly check and match a retained native receipt")
        if command == "prove-joint-identification":
            proof.add_argument("--decision-task", type=Path, help="original /5 reading-conflict, /8 probability-range, /10 threshold-passage, /11 guarded-response or /12 guarded-epoch task")
            proof.add_argument("--decision-task-digest", help="independently adopted SHA-256 of the decision task file")
            proof.add_argument("--decision-assessment", type=Path,
                               help="JSON with baseline and candidate entries containing answer, criterion_satisfied "
                                    "and task_utility. An unresolved decision requires false and null for both arms.")
        add_lean_options(proof)
    for name, help_text in (
        ("inspect-scientific", "admit scientific source and inspect declarations and obligations"),
        ("verify-scientific", "verify admitted scientific packets with content-addressed attachments"),
    ):
        s = sub.add_parser(name, help=help_text)
        s.add_argument("source", type=Path)
        s.add_argument("--dependency", type=Path, action="append", default=[],
                       help="original source bytes of a pinned local library; repeatable")
        s.add_argument("--output", type=Path, help="publish the same JSON record to a new file")
        if name == "verify-scientific":
            s.add_argument("--artifact", type=Path, help="verify the scientific declarations from a validated compilation")
            s.add_argument("--attachment", type=Path, action="append", default=[],
                           help="attachment bytes, keyed by their computed SHA-256 digest; repeatable")
            s.add_argument("--request", action="append", default=[], metavar="BINDING=PATH",
                           help="independent original UQ request bytes for one binding; repeatable")
    confirmation_workflow = sub.add_parser("workflow-confirmation",
                                           help="run an approved workflow with one durable protected producer read")
    confirmation_workflow.add_argument("--selection", type=Path, required=True)
    confirmation_workflow.add_argument("--selection-sha256", required=True)
    confirmation_workflow.add_argument("--sealed-original", type=Path, action="append", required=True,
                                       help="host-controlled sealed file location, repeat for each protected original")
    confirmation_workflow.add_argument("--authority", nargs=2, metavar=("PATH", "SHA256"),
                                       help="host-selected detached custodian and reviewer approvals for version 3")
    confirmation_workflow.add_argument("--authority-trust", nargs=2, metavar=("PATH", "SHA256"),
                                       help="current independently selected approval trust snapshot")
    confirmation_workflow.add_argument("--max-approval-age", type=int)
    confirmation_workflow.add_argument("--output", type=Path, required=True)
    for name in ("workflow", "replay-workflow", "answer-task", "assess-answers", "replay-answers"):
        w = sub.add_parser(name, help="evaluate and independently replay all applicable scientific layers")
        w.set_defaults(_direct_source=True)
        w.add_argument("source", type=Path)
        w.add_argument("--dependency", type=Path, action="append", default=[])
        w.add_argument("--source-package", metavar=("MANIFEST", "SHA256"), nargs=2, action="append", default=[],
                       help="load an external library using a separately selected manifest digest")
        w.add_argument("--package-root", type=Path, action="append", default=[], help="external library source directory")
        w.add_argument("--package-policy", type=Path, help="host selection of signed source-package reviews")
        w.add_argument("--package-trust", type=Path, help="host-selected current trust snapshot")
        w.add_argument("--package-material", type=Path, action="append", default=[], help="original governance artifact")
        w.add_argument("--output", type=Path, required=True)
        if name.startswith("replay-"):
            w.add_argument("--receipt", type=Path, required=True)
        if name in {"workflow", "replay-workflow"}:
            w.add_argument("--module-lock", type=Path, help="original independently selected module lock")
            w.add_argument("--module-lock-sha256", help="approved raw digest of the original module lock")
            w.add_argument("--inputs", type=Path)
            w.add_argument("--attachment", type=Path, action="append", default=[])
            w.add_argument("--producer-registry", type=Path, help="independent host registry manifest")
            w.add_argument("--producer-original", type=Path, action="append", default=[], help="original material pinned by the registry")
            w.add_argument("--producer-readout", nargs=2, metavar=("MANIFEST", "SHA256"),
                           help="independently selected original published producer readout")
            w.add_argument("--producer-readout-trust", nargs=2, metavar=("SNAPSHOT", "SHA256"),
                           help="current trust original and its independently selected digest")
            w.add_argument("--producer-readout-max-age", type=int, help="maximum current trust age in seconds")
            w.add_argument("--producer-readout-replacement", nargs=2, metavar=("HOST_SELECTION", "SHA256"),
                           help="independently selected original signed solver replacement companion")
            w.add_argument("--host-selection", type=Path, help="independently selected composed workflow host approval")
            w.add_argument("--host-selection-sha256", help="independent digest of the host approval bytes")
            w.add_argument("--host-trust-snapshot", type=Path, help="original separately supplied host trust snapshot")
            w.add_argument("--host-evaluation-time", type=int, help="host evaluation time in Unix seconds")
            w.add_argument("--host-trust-max-age", type=int, help="maximum age of the host trust snapshot in seconds")
            add_lean_options(w)
            w.set_defaults(lean_timeout=None)
            targets = w.add_mutually_exclusive_group()
            targets.add_argument("--request", action="append", default=[], metavar="BINDING=PATH")
            targets.add_argument("--certificate-request", type=Path)
            if name == "workflow":
                w.add_argument("--binding", help="binding to execute (defaults to the claim's observed center or result)")
        else:
            w.add_argument("--request", action="append", required=True, metavar="BINDING=PATH")
            if name == "answer-task":
                w.add_argument("--native-reference", metavar="BINDING", action="append", default=[],
                               help="require fresh native proof for a coupled history or coupled stratigraphic "
                                    "posterior binding; repeatable")
                w.add_argument("--reference-environment", metavar="SHA256",
                               help="adopt this proof environment manifest digest for the native references")
                w.add_argument("--category", nargs=4, action="append", default=[],
                               metavar=("SLOT", "BINDING", "OPERATOR", "OUTPUT"))
                w.add_argument("--interval-set", nargs=4, action="append", default=[],
                               metavar=("SLOT", "BINDING", "OPERATOR", "OUTPUT"))
                w.add_argument("--exact-interval-union", nargs=5, action="append", default=[],
                               metavar=("SLOT", "BINDING", "OPERATOR", "OUTPUT", "UNIT"),
                               help="match the complete attainable set in the registered unit")
                w.add_argument("--outer-interval-union", nargs=6, action="append", default=[],
                               metavar=("SLOT", "BINDING", "OPERATOR", "OUTPUT", "UNIT", "MAX_TOTAL_WIDTH"),
                               help="cover every reference interval within the registered total width")
                w.add_argument("--point", nargs=6, action="append", default=[],
                               metavar=("SLOT", "BINDING", "OPERATOR", "OUTPUT", "UNIT", "ABS_TOLERANCE"))
                w.add_argument("--enclosure", nargs=6, action="append", default=[],
                               metavar=("SLOT", "BINDING", "OPERATOR", "OUTPUT", "UNIT", "MAX_WIDTH"))
                w.add_argument("--world", action="append", default=[], metavar="SLOT=WORLD",
                               help="select the registered world for a per-world answer slot")
                w.add_argument("--reading", action="append", default=[], metavar="SLOT=READING",
                               help="select one registered channel for an individual reading fit")
                w.add_argument("--archive", action="append", default=[], metavar="SLOT=ARCHIVE",
                               help="select the registered archive for a calendar-conditioned archive probability")
                w.add_argument("--component", action="append", default=[], metavar="SLOT=COMPONENT",
                               help="select an original chronology mode for a mode probability")
            else:
                w.add_argument("--task", nargs=2, required=True, metavar=("PATH", "SHA256"))
                submit = w.add_mutually_exclusive_group(required=True)
                submit.add_argument("--answer-file", type=Path)
                submit.add_argument("--answer-source", type=Path)
                w.add_argument("--answer-dependency", action="append", type=Path, default=[])
                w.add_argument("--attachment", type=Path, action="append", default=[])
                add_lean_options(w)
                w.set_defaults(default_lean_timeout=w.get_default("lean_timeout"), lean_timeout=None)
    diagnostic = sub.add_parser("diagnose", help="trace source errors and unresolved scientific decisions")
    diagnostic.add_argument("source", type=Path)
    diagnostic.add_argument("--dependency", type=Path, action="append", default=[])
    diagnostic.add_argument("--module-lock", type=Path, help="independently selected original module lock")
    diagnostic.add_argument("--module-lock-sha256", help="approved digest of the selected lock")
    diagnostic.add_argument("--json", action="store_true", help="emit structured findings including exact intervals")
    e = sub.add_parser("explain", help="explain original 1.0 source or a retained record without executing it")
    explanation = e.add_mutually_exclusive_group(required=True)
    explanation.add_argument("receipt", type=Path, nargs="?")
    explanation.add_argument("--source", type=Path, help="original scientific source, including its declarations and evidence roles")
    e.add_argument("--dependency", type=Path, action="append", default=[], help="explicit original dependency for a source explanation")
    e.add_argument("--module-lock", type=Path, help="original independently selected lock for --source")
    e.add_argument("--module-lock-sha256", help="host-approved digest of the original lock")
    views = e.add_mutually_exclusive_group()
    views.add_argument("--expanded", action="store_true", help="print editable explicit question source")
    views.add_argument("--library", action="store_true", help="inspect typed source contracts, effects and uses")
    views.add_argument("--library-json", action="store_true", help="emit the source catalogue with question evidence")
    views.add_argument("--claim-json", action="store_true", help="emit the machine-readable claim explanation")
    e.add_argument("--claim", metavar="NAME_OR_ID", help="trace a claim or requirement in the selected scientific source")
    diff = sub.add_parser("diff", help="compare two original 1.0 sources and identify affected claims")
    diff.add_argument("--preview", action="store_true", help="trace affected declarations, questions and review units")
    diff.add_argument("--why", metavar="ADDRESS", help="trace one edited claim or reusable definition to its cause")
    diff.add_argument("before", type=Path)
    diff.add_argument("after", type=Path)
    diff.add_argument("--before-dependency", type=Path, action="append", default=[])
    diff.add_argument("--after-dependency", type=Path, action="append", default=[])
    diff.add_argument("--before-inputs", type=Path, help="original exact inputs for the before source")
    diff.add_argument("--after-inputs", type=Path, help="original exact inputs for the revised source")
    for side in ("before", "after"):
        diff.add_argument(f"--{side}-module-lock", type=Path, help=f"original selected lock for the {side} source")
        diff.add_argument(f"--{side}-module-lock-sha256", help=f"host-approved digest of the {side} lock")
    for name in ("parse", "check", "compile", "run", "run-compiled", "replay", "validate-compilation", "certify", "replay-certificate"):
        c = sub.add_parser(name, help=SUMMARIES[name])
        c.set_defaults(_direct_source=True)
        c.add_argument("source", type=Path)
        if name != "parse":
            c.add_argument("--dependency", type=Path, action="append", default=[])
        if name == "check":
            c.add_argument("--json", action="store_true", help="show complete machine-readable question records")
        if name in {"check", "compile"}:
            c.add_argument("--module-lock", type=Path, help="original independently selected module lock")
            c.add_argument("--module-lock-sha256", help="host-approved digest of the original module lock")
        if name in {"compile", "run", "run-compiled", "certify"}:
            c.add_argument("--output", type=Path, required=True)
        if name in {"run", "run-compiled", "replay"}:
            c.add_argument("--inputs", type=Path, help="exact typed input values; floats are rejected")
        if name in {"run", "run-compiled"}:
            c.add_argument("--binding", default="result")
            for key, value in asdict(Limits()).items():
                c.add_argument("--" + key.replace("_", "-"), type=int, default=value)
        if name in {"replay", "replay-certificate"}:
            c.add_argument("--receipt", type=Path, required=True)
        if name in {"validate-compilation", "run-compiled"}:
            c.add_argument("--artifact", type=Path, required=True)
        if name in {"certify", "replay-certificate"}:
            if name == "certify":
                c.add_argument("--artifact", type=Path, help="verify the proof graph of a validated compilation")
            c.add_argument("--request", type=Path, required=True, help="independently adopted target and assumption contract")
            c.add_argument("--backend", choices=("exact-rational", "strict-lean"), default="exact-rational")
            add_lean_options(c)
    if register is not None:
        register(sub)
    return document_options(p)


@contextmanager
def _forecast_journal(path):
    """Publish a forecast stream only after the computation has returned."""
    if path is None:
        yield None
        return
    path.parent.mkdir(parents=True, exist_ok=True)
    temp = None
    try:
        with tempfile.NamedTemporaryFile(dir=path.parent, prefix=".forecast-", delete=False) as stream:
            temp = Path(stream.name)
            yield stream
            stream.flush()
            os.fsync(stream.fileno())
        os.link(temp, path)
    except FileExistsError:
        raise LanguageError("OUTPUT_EXISTS", f"Choose a new journal path: {path}") from None
    finally:
        if temp:
            temp.unlink(missing_ok=True)


def _study_original(path, names):
    """Use only bytes already selected by the caller to name diagnostic locations."""
    from .modules import source_digest
    from .studies.program import _read_source

    raw = _read_source(path)
    names.setdefault(source_digest(raw), path)
    return raw


def _source_location(site, names):
    """Fall back to the original identity for retained or unavailable sources."""
    if not isinstance(site, dict) or not isinstance(site.get("span"), dict):
        return "source location unavailable"
    span = site["span"]
    pin = site.get("source_sha256")
    if not isinstance(pin, str) or not all(type(span.get(k)) is int for k in ("line", "column")):
        return "source location unavailable"
    location = f"{names.get(pin, pin)}:{span['line']}:{span['column']}"
    return f"{location} ({pin})" if pin in names else location


def _study_error(error, source, names):
    from .api import _language_diagnostic

    detail = _language_diagnostic(error)
    note_result(detail, "diagnostic")
    location = (_source_location(detail, names) if "related" in detail else
                f"{source}:{error.span.line}:{error.span.column}")
    print(f"{location}  {error.code}  {error.message}", file=sys.stderr)
    for site in detail.get("related", ()):
        print("  Related source", _source_location(site, names), file=sys.stderr)
    if premises := detail.get("proof_premises"):
        if first := premises["first_unmet"]:
            print("  First unmet premise", first["premise"], first["remedy"], file=sys.stderr)
        if premises["lost_conclusions"]:
            print("  Unavailable conclusions", ", ".join(premises["lost_conclusions"]), file=sys.stderr)


def _study_proposal_command(args):
    from .api import preview_study_proposal
    from .studies.adjacent import module_sources, originals
    from .studies.proposal import display

    if (args.issue_only or args.issued or args.receipt or args.data_root or args.archive_root or args.journal
            or args.adopt_plan is not None or args.adopt_plan_sha256 is not None
            or any(getattr(args, key, None) for key in ("plan", "parent", "develop", "selected", "freeze_only", "original"))
            or any(getattr(args, key, None) is not None for key in (
                "lean", "lean_dependencies", "proof_store", "lean_timeout", "proof_environment_root",
                "proof_environment_manifest", "proof_environment_digest", "owned_library", "owned_library_digest"))):
        raise LanguageError("STUDY_PROPOSAL_SCOPE", "Proposal inspection accepts source originals only")
    if args.write_candidate is not None:
        if args.propose is None:
            raise LanguageError("STUDY_PROPOSAL_SCOPE", "Use --write-candidate with --propose")
        if args.output is not None and args.output.resolve() == args.write_candidate.resolve():
            raise LanguageError("OUTPUT_EXISTS", "Choose distinct paths for the source and the proposal report")
    if not (args.proposal_menu or args.propose is not None):
        raise LanguageError("STUDY_PROPOSAL_SCOPE", "Select --proposal-menu or --propose")
    names = {}
    try:
        from .studies.program import preflight_study

        source = _study_original(args.source, names)
        preflight_study(source, proposal=True)
        supplied = module_sources(_study_original(path, names) for path in args.proposal_dependency)
        dependencies = originals(args.source, source, supplied)
        result = preview_study_proposal(source, proposal=args.propose, dependencies=dependencies)
    except LanguageError as error:
        if args.json:
            raise
        _study_error(error, args.source, names)
        return 2
    if args.write_candidate is not None:
        write_bytes_new(args.write_candidate, result.candidate_source)
    if args.output is not None:
        write_new(args.output, result.report, compact_if_needed=True)
    note_result(result.report, "study-proposal")
    if args.json:
        emit(result.report)
    else:
        print(display(result.report))
    return 0


def _study_modules(paths, names):
    from .studies.adjacent import module_sources

    def originals():
        for path in paths:
            if path.suffix != ".sci":
                raise LanguageError("STUDY_PHASE", "Select a .sci source for each study dependency")
            yield _study_original(path, names)

    return module_sources(originals())


def _study_adoption(args):
    """Check the approved bytes before opening a receipt, journal or data source."""
    from .modules import source_digest

    if args.adopt_plan is None and args.adopt_plan_sha256 is None:
        return None
    if (args.adopt_plan is None or args.adopt_plan_sha256 is None or args.original or args.journal
            or not (args.issue_only or args.issued)):
        raise LanguageError("STUDY_PHASE", "Supply --adopt-plan with --adopt-plan-sha256 for "
                            "--issue-only or --issued with equation modules")
    raw = read(args.adopt_plan)
    if source_digest(raw) != args.adopt_plan_sha256:
        raise LanguageError("STUDY_CONTRACT", "The saved study plan differs from its approved SHA-256")
    return raw


def study_command(args):
    from .studies import check_study, predict_study, replay_study

    if args.command == "study":
        prior_selection = args.parent_module_lock is not None or args.parent_module_lock_sha256 is not None
        if prior_selection and args.parent is None:
            raise LanguageError("STUDY_PHASE", "Choose a previous graph lock with --plan --parent")
        if (prior_selection or args.module_lock is not None or args.module_lock_sha256 is not None) and not args.plan:
            raise LanguageError("STUDY_PHASE", "Select graph locks only with --plan")
    if args.command == "study" and (args.study_modules or args.parent_dependency is not None):
        if args.develop or args.original or args.proposal_menu or args.propose is not None or args.proposal_dependency or args.write_candidate:
            raise LanguageError("STUDY_PHASE", "Keep calculation modules separate from proposal and data-only modes")
        if args.parent_dependency is not None and not (args.plan and args.parent):
            raise LanguageError("STUDY_PHASE", "Select previous modules only with --plan --parent")
    if args.command == "study" and (args.proposal_menu or args.propose is not None
                                    or args.write_candidate is not None or args.proposal_dependency):
        return _study_proposal_command(args)
    if args.command == "pack-study":
        from .studies.program import pack_file
        write_bytes_new(args.output, pack_file(args.source))
        return 0
    if args.command == "study":
        from .studies.program import display
        from .api import study_file

        names = {}
        try:
            if args.journal and args.output and args.journal.resolve() == args.output.resolve():
                raise LanguageError("FORECAST_RECEIPT", "Choose distinct journal and receipt paths")
            if args.parent is not None and not args.plan:
                raise LanguageError("STUDY_PHASE", "Use --parent with --plan")
            if (args.selected or args.freeze_only) and not args.develop:
                raise LanguageError("STUDY_PHASE", "Use selection and freeze with --develop")
            if args.original and not args.issue_only:
                raise LanguageError("STUDY_PHASE", "Use data-only originals with --issue-only")
            if args.plan and (args.lean is not None or args.journal or args.archive_root):
                raise LanguageError("STUDY_PHASE", "Inspect the source separately from proof, data and journal options")
            from .studies.program import preflight_study

            # Check capabilities before reading issued or approved originals.
            # File execution separately admits the source snapshot it uses.
            preflight_study(_study_original(args.source, names), plan=args.plan, original=args.original,
                            develop=args.develop, receipt=args.receipt, issue_only=args.issue_only,
                            issued=args.issued, journal=args.journal, proof_backend=args.lean,
                            archive_root=args.archive_root, data_root=args.data_root, adopted_plan=args.adopt_plan,
                            adopted_plan_sha256=args.adopt_plan_sha256, modules=bool(args.study_modules),
                            locks=prior_selection or args.module_lock is not None or args.module_lock_sha256 is not None)
            adopted = _study_adoption(args)
            backend = workflow_proof_backend(args)
            if args.develop and (backend is not None or args.journal or args.archive_root or args.receipt):
                raise LanguageError("STUDY_PHASE", "Separate editor history from scientific execution")
            modules = _study_modules(args.study_modules, names)
            receipt = json_document(read(args.receipt)) if args.receipt else None
            if args.receipt and type(receipt) is not dict:
                raise LanguageError("STUDY_REPLAY_MISMATCH", "Supply an exact review object")
            prior = json_document(read(args.issued)) if args.issued else None
            if args.issued and type(prior) is not dict:
                raise LanguageError("FORECAST_RECEIPT", "Supply an exact forecast receipt")
            if args.develop:
                result = study_file(args.source, develop=args.develop, freeze_only=args.freeze_only,
                                    selected=args.selected)
            elif args.original:
                if args.journal or args.archive_root:
                    raise LanguageError("STUDY_PHASE", "Keep data-only inputs separate from archive options")
                result = study_file(args.source, original=read(args.original, 8_000_000),
                                    issue_only=True, proof_backend=backend, receipt=receipt)
            elif args.plan:
                previous_modules = (None if args.parent_dependency is None else
                                    _study_modules(args.parent_dependency, names))
                current_lock = read_selected_module_lock(args.module_lock, args.module_lock_sha256)
                prior_lock = read_selected_module_lock(args.parent_module_lock, args.parent_module_lock_sha256,
                                                       prefix="parent-")
                result = study_file(args.source, plan=True, parent=args.parent, receipt=receipt,
                                    dependencies=modules, parent_dependencies=previous_modules,
                                    module_lock=current_lock, module_lock_sha256=args.module_lock_sha256,
                                    parent_module_lock=prior_lock, parent_module_lock_sha256=args.parent_module_lock_sha256)
            else:
                with _forecast_journal(args.journal) as journal:
                    result = study_file(args.source, receipt=receipt, proof_backend=backend, dependencies=modules,
                                        adopted_plan=adopted, adopted_plan_sha256=args.adopt_plan_sha256,
                                        issue_only=args.issue_only, issued=prior, journal=journal,
                                        archive_root=args.archive_root, data_root=args.data_root)
        except LanguageError as error:
            if args.json:
                raise
            _study_error(error, args.source, names)
            from .registry import diagnostic_hint

            if hint := diagnostic_hint(error.code, args.command):
                print(hint["next"], hint["command"], file=sys.stderr)
            return 2
        note_result(result, "study-review")
        if args.output or args.json:
            published = _json_output(result, compact_if_needed=True)
            if args.output:
                write_bytes_new(args.output, published)
        if args.json:
            note_result(result, "result")
            _stdout_bytes(published)
        else:
            if receipt is not None:
                print("Replayed exact review")
            print(display(result, args.source.name))
        if (args.develop or args.plan or result.get("issuance") in ("prediction_only", "checkpoint")
                or result.get("status") == "DOCUMENTARY_ONLY"
                or (result.get("profile") == "scicert-scientific-investigation/1"
                    and result.get("status") == "PLANNED" and result.get("execution_established") is False)):
            return 0
        return {"SUPPORTED": 0, "REFUTED": 1, "BALANCE_FAILED": 1}.get(result["status"], 3)
    source = read(args.source, 65536)
    if args.command == "predict-study":
        result = predict_study(source)
    else:
        from .studies import _source, select_review

        select_review(_source(source), data=args.data, inputs=args.inputs, provider=args.provider,
                      forecast=args.forecast)
        data = None
        if args.data is not None:
            key, equal, path = args.data.partition("=")
            if not equal or not key or not path:
                raise LanguageError("STUDY_DATA", "Use --data NAME=CSV")
            data = {key: read(Path(path), 65536)}
        options = dict(data=data, inputs=read(args.inputs, 131072) if args.inputs else None,
                       provider=read(args.provider, 65536) if args.provider else None,
                       forecast=json_document(read(args.forecast)) if args.forecast else None)
        if args.forecast and type(options["forecast"]) is not dict:
            raise LanguageError("STUDY_FORECAST_MISMATCH", "Expected a saved prediction object")
        if args.command == "replay-study":
            result = replay_study(source, json_document(read(args.receipt)), **options)
        else:
            result = check_study(source, **options)
    if args.output:
        write_new(args.output, result)
    if args.summary:
        from .studies import summary
        emit(summary(result))
    else:
        emit(result)
    if result["status"] in {"SUPPORTED", "VERIFIED"}:
        return 0
    if result["status"] in {"BALANCE_FAILED", "REFUTED"}:
        return 1
    return 3


def _exposed_documents(pairs, sources):
    if len(pairs) != len(sources) or {k for k, _ in pairs} != set(sources):
        raise LanguageError("TENSOR_INPUT", "give one file per declared exposed slot")
    remaining = MAX_WIRE_BYTES
    documents = {}
    for slot, filename in pairs:
        path = Path(filename).absolute()
        if path.resolve(strict=True) != path or not path.is_file():
            raise LanguageError("TENSOR_INPUT", "expected a regular, unlinked source path")
        documents[slot] = read(path, remaining)
        remaining -= len(documents[slot])
    return documents


def _calibration_inputs(args):
    from .calibration_history import MAX_PLAN, select_calibration
    declaration = read(args.calibration_plan, MAX_PLAN)
    plan = select_calibration(declaration, args.calibration_plan_sha256)
    return declaration, _exposed_documents(args.exposed_file or [], plan["sources"])


def _inquiry_inputs(args):
    from .inquiry_history import MAX_PLAN, select_history
    declaration = read(args.inquiry_plan, MAX_PLAN)
    plan = select_history(declaration, args.inquiry_plan_sha256)
    return declaration, _exposed_documents(args.exposed_file or [], plan["sources"])


@contextmanager
def _archive_accounting(args):
    """Keep this invocation's work separate from the immutable scientific archive."""
    path = args.accounting
    if path is None:
        yield None
        return
    if path.exists() or path.is_symlink():
        raise LanguageError("OUTPUT_EXISTS", f"Choose a new accounting file at a different path from {path}")
    if path.resolve().is_relative_to(args.directory.resolve()):
        raise LanguageError("TRACE_ACCOUNTING", "Keep accounting outside the trace directory")
    counters = {}
    try:
        yield counters
    finally:
        if counters:
            write_new(path, counters, compact_if_needed=True)


def _trace_command(args, source, dependencies, inputs):
    from .segmented_trace import run_segmented

    limits = asdict(Limits())
    limits.update({key: getattr(args, key) for key in limits if getattr(args, key) is not None})
    with _archive_accounting(args) as counters:
        report = run_segmented(
            source, directory=args.directory, dependencies=dependencies,
            artifact=read(args.artifact) if args.artifact is not None else None,
            inputs=inputs, binding="result" if args.binding is None else args.binding, limits=limits,
            segment_events=1024 if args.segment_events is None else args.segment_events,
            resume=getattr(args, "resume", None), expected_manifest=getattr(args, "review_manifest", None),
            pause_after=getattr(args, "pause_after", None), accounting=counters,
        )
    _stdout_bytes(_json_output(report, compact_if_needed=True))
    note_result(report, "execution")
    return {"SUCCESS": 0, "PAUSED": 3}.get(report["outcome"], 1)


def main(argv=None):
    return _main(argv)


def _main(argv=None, *, register=None, attachments=None, requests=None, readout=None):
    """Inject trusted parser extensions and host readers without exposing CLI switches."""
    attachment_reader = scientific_attachments if attachments is None else attachments
    request_reader = scientific_requests if requests is None else requests
    args = None
    try:
        command_parser = parser(register=register)
        args = command_parser.parse_args(argv)
        handler = getattr(args, "_language_handler", None)
        if handler is not None:
            return handler(args)
        if args.command == "cycle":
            return _cycle_command(args)
        if args.command == "estimate":
            return _estimate_command(args)
        if args.command == "simulate":
            return _simulate_command(args)
        if args.command == "trace-checkpoint":
            if args.ordered_scan:
                from .ordered_scan import latest_scan_checkpoint as discover
            else:
                from .segmented_trace import latest_checkpoint as discover
            emit({"checkpoint": discover(args.directory), "scope": "discovery_only",
                  "archive": "ordered-scan" if args.ordered_scan else "trace",
                  "resume_authorized": False, "execution_established": False})
            return 0
        if args.command == "project-calibration":
            from .calibration_history import project_calibration
            declaration, docs = _calibration_inputs(args)
            projected = project_calibration(declaration, args.calibration_plan_sha256, docs,
                                            args.directory, args.review_manifest)
            note_result(projected, "result")
            emit(projected)
            return 0
        if args.command == "project-inquiry":
            from .inquiry_history import project_history
            declaration, docs = _inquiry_inputs(args)
            projected = project_history(declaration, args.inquiry_plan_sha256, docs, args.procedure,
                                        args.directory, args.review_manifest)
            note_result(projected, "result")
            emit(projected)
            return 0
        if args.command == "project-tensors":
            from .tensor_projection import (MAX_PLAN, MAX_SELECTION, project_source, select_projection,
                                            _selection)
            declaration = read(args.tensor_plan, MAX_PLAN)
            plan = select_projection(declaration, args.tensor_plan_sha256)
            choice = read(args.selection, MAX_SELECTION)
            _selection(plan, choice, args.selection_sha256)
            source = read(args.source, 1_000_000)
            dependencies = tuple(read(path, 1_000_000) for path in args.dependency)
            note_originals(source, dependencies)
            manifest = project_source(
                source, dependencies=dependencies, plan_bytes=declaration,
                plan_sha256=args.tensor_plan_sha256, selection_bytes=choice,
                selection_sha256=args.selection_sha256, directory=args.directory,
                documents=_exposed_documents(args.exposed_file, plan["sources"]),
                inputs_sha256=args.execute_inputs_sha256, expected_manifest=args.review_manifest,
                max_stages=args.max_stages, max_steps=args.max_steps)
            note_result(manifest, "execution" if manifest["execution"] else "result")
            emit(manifest)
            return 0 if manifest["outcome"] in ("PROJECTED", "SUCCESS") else 1
        if args.command == "ordered-scan":
            from .ordered_scan import ordered_scan
            source = read(args.source, 1_000_000)
            dependencies = tuple(read(path, 1_000_000) for path in args.dependency)
            note_originals(source, dependencies)
            options = {}
            if args.calibration_plan is not None:
                if any(x is not None for x in (args.tensor_plan_sha256, args.public_json,
                                               args.inquiry_plan_sha256, args.procedure)):
                    raise LanguageError("INQUIRY_HISTORY", "calibration requires the whole roster alone")
                declaration, documents = _calibration_inputs(args)
                options = dict(calibration_plan=declaration, calibration_plan_sha256=args.calibration_plan_sha256,
                               documents=documents)
            elif args.calibration_plan_sha256 is not None:
                raise LanguageError("INQUIRY_HISTORY", "choose a calibration plan for this identity")
            elif args.inquiry_plan is not None:
                if args.tensor_plan_sha256 is not None or args.public_json is not None or not args.procedure:
                    raise LanguageError("INQUIRY_HISTORY", "select one inquiry source and ordered procedures")
                declaration, documents = _inquiry_inputs(args)
                options = dict(inquiry_plan=declaration, inquiry_plan_sha256=args.inquiry_plan_sha256,
                               procedures=args.procedure, documents=documents)
            elif any(x is not None for x in (args.inquiry_plan_sha256, args.procedure, args.exposed_file)):
                raise LanguageError("INQUIRY_HISTORY", "learning journals require a selected inquiry plan")
            elif args.tensor_plan is not None:
                from .tensor_input import MAX_PLAN, select_plan
                declaration = read(args.tensor_plan, MAX_PLAN)
                selected = select_plan(declaration, args.tensor_plan_sha256)
                documents = _exposed_documents(args.public_json or [], selected["sources"])
                options = dict(tensor_plan=declaration, tensor_plan_sha256=args.tensor_plan_sha256,
                               documents=documents)
            elif args.public_json is not None or args.tensor_plan_sha256 is not None:
                raise LanguageError("TENSOR_INPUT", "public slots require a selected tensor plan")
            raw = read(args.inputs) if args.inputs is not None else None
            with _archive_accounting(args) as counters:
                manifest = ordered_scan(source, raw, inputs_sha256=args.inputs_sha256, **options,
                                        columns=args.column, width=args.width, max_blocks=args.max_blocks,
                                        max_steps=args.max_steps, dependencies=dependencies,
                                        directory=args.directory, expected_manifest=args.review_manifest,
                                        checkpointed=args.checkpointed or args.resume is not None,
                                        resume=args.resume, accounting=counters)
            summary = {k: manifest[k] for k in ("identity", "outcome", "diagnostic", "steps",
                                                "trace_events", "receipt_bytes", "authority")}
            summary.update(blocks=len(manifest["blocks"]), reviewed=args.review_manifest is not None)
            if "last_checkpoint" in manifest:
                summary.update(last_checkpoint=manifest["last_checkpoint"], checkpoint_bytes=manifest["checkpoint_bytes"])
            note_result(summary, "execution")
            emit(summary)
            return 0 if manifest["outcome"] == "SUCCESS" else 1
        if args.command == "revise":
            from .api import revise
            emit(revise(read(args.source, 1_000_000), record=args.record,
                        dependencies=tuple(read(p, 1_000_000) for p in args.dependency),
                        selected=args.selected, freeze_only=args.freeze_only))
            return 0
        if args.command == "effort-inventory":
            from .authoring import effort_inventory
            emit(effort_inventory(read(args.source, 1_000_000),
                                  tuple(read(p, 1_000_000) for p in args.dependency)))
            return 0
        if args.command == "record":
            from functools import partial

            dispatch = partial(_main, register=register, attachments=attachments, requests=requests, readout=readout)
            return record_command(args, dispatch)
        if args.command == "agent":
            from .api import author_session
            if args.write_edit and args.action != "propose":
                raise LanguageError("AGENT_EXPORT", "only proposals can export edited source")
            session = author_session(args.journal, read(args.source, 1_000_000),
                                     tuple(read(p, 1_000_000) for p in args.dependency),
                                     sites=tuple(args.editable), budget=args.limit)
            fields = {key: getattr(args, key)
                      for key in ("operation", "target", "site", "expression", "prediction", "adverse", "prior")
                      if getattr(args, key) is not None}
            answer = session.ask(args.action, args.id, **fields)
            if args.write_edit and answer["status"] == "PROPOSED":
                write_bytes_new(args.write_edit, answer["result"]["source"].encode("utf-8"))
            emit(answer)
            return 2 if answer["status"] == "REFUSED" else 0
        if args.command == "investigate":
            from .investigation import Investigation, interact, describe
            if args.before_dependency and args.before is None:
                raise LanguageError("INVESTIGATION", "supply the earlier source with earlier imports")
            old = None if args.before is None else (
                read(args.before, 1_000_000), tuple(read(p, 1_000_000) for p in args.before_dependency))
            source = read(args.source, 1_000_000)
            dependencies = tuple(read(p, 1_000_000) for p in args.dependency)
            view = Investigation(source, dependencies, before=old)
            if args.development_view is not None:
                from .investigation import Projection
                from .scientific_discrepancy import exposed_view
                public = json_document(read(args.development_view, 512_000))
                comparisons = exposed_view(public, source, dependencies)
                released = Projection("exposed-development", view.closure, comparisons=comparisons)
                view = Investigation(source, dependencies, before=old, audience=released.audience, released=released)
            if args.diagnostic_view is not None:
                from .scientific_diagnosis import diagnose, render

                report = diagnose(view, json_document(read(args.diagnostic_view, 512_000)), decision=args.target,
                                  field=args.field, site=args.site, start=args.start, end=args.end)
                if args.json:
                    emit(report)
                else:
                    print(render(report))
            elif args.interactive:
                interact(view, sys.stdin, sys.stdout)
            elif args.preview:
                emit(view.preview(read(args.preview, 1_000_000)))
            else:
                result = view.ask(args.ask, args.target, field=args.field, site=args.site,
                                  start=args.start, end=args.end)
                if args.json:
                    emit(result)
                else:
                    print(describe(result))
            return 0
        if args.command in {"study", "pack-study", "predict-study", "check-study", "replay-study"}:
            return study_command(args)
        if args.command in {"review-affine-compilation", "review-affine-pipeline", "review-closed-array-compilation",
                            "review-selected-compilation"}:
            from io import BytesIO

            from scicert.core.codec import raw_digest
            from scicert.evidence import scientific_language_review
            from scicert.policy.trust_snapshot import read_trust_snapshot

            code, review = {
                "review-affine-compilation": ("W54_LANGUAGE_AFFINE_REVIEW", scientific_language_review.review_affine_call),
                "review-affine-pipeline": ("W54_LANGUAGE_PIPELINE_REVIEW", scientific_language_review.review_affine_pipeline),
                "review-closed-array-compilation": ("W54_LANGUAGE_ARRAY_REVIEW", scientific_language_review.review_closed_array),
                "review-selected-compilation": (
                    "W54_LANGUAGE_SELECTED_COMPILATION", scientific_language_review.review_selected_compilation,
                ),
            }[args.command]
            if args.output.exists() or args.output.is_symlink():
                raise LanguageError("OUTPUT_EXISTS", f"choose a new receipt path: {args.output}")
            if args.output.resolve() in (args.proof_source.resolve(), args.proof_source.with_suffix(".olean").resolve()):
                raise LanguageError("PROOF_OUTPUT_PATH", "Use distinct paths for the proof, object and JSON receipt")
            selected = args.command == "review-selected-compilation"
            if selected:
                from .modules import MAX_MODULES

                if not 5 <= len(args.attachment) <= MAX_MODULES + 7:
                    raise LanguageError(code + "_ORIGINALS", "Supply the selected audit and program originals")
            elif len(args.attachment) != 5:
                raise LanguageError(code + "_ORIGINALS", "Supply the five selected audit originals")
            trust = read(args.trust, 65_536)
            if raw_digest(trust) != args.trust_sha256:
                raise LanguageError(code + "_TRUST", "Original trust digest differs from the host pin")
            originals = scientific_attachments(args.attachment, total_limit=64 * 1024 * 1024 if selected else None)
            result = review(
                read(args.selection, 65_536), read(args.receipt), expected_selection_sha256=args.selection_sha256,
                trust=read_trust_snapshot(BytesIO(trust)), original=originals.__getitem__, now=args.evaluation_time,
                max_age=args.max_age, proof_backend=selected_lean(args), proof_source=args.proof_source,
            )
            write_new(args.output, result)
            emit(result)
            return 0
        if args.command == "workflow-confirmation":
            from .confirmation_workflow import CAPTURE, run_selected

            if args.output.exists() or args.output.is_symlink():
                raise LanguageError("OUTPUT_EXISTS", f"choose a new output path: {args.output}")
            result = run_selected(args.selection, args.selection_sha256, sealed_originals=args.sealed_original,
                                  authority_selection=args.authority, authority_trust=args.authority_trust,
                                  max_approval_age=args.max_approval_age)
            write_new(args.output, result)
            emit(result)
            if result["format"] == CAPTURE:
                outcome = result["accounting"]["terminal_outcome"]
                if outcome in ("UNSUPPORTED", "RESOURCE_LIMIT"):
                    return 3
                return workflow_exit(result["workflow"]) if outcome == "SUCCESS" else 1
            return workflow_exit(result)
        if args.command in {"prepare-quantity-comparison", "prepare-geolean-quantity-comparison"}:
            from .quantity_comparison import MAX_REQUEST_BYTES, prepare_quantity_comparison
            from .quantity_comparison_geolean import prepare_geolean_quantity_comparison

            prepare = (prepare_geolean_quantity_comparison if args.command == "prepare-geolean-quantity-comparison"
                       else prepare_quantity_comparison)
            result = prepare(
                read(args.source, 1_000_000), read(args.request, MAX_REQUEST_BYTES), request_sha256=args.request_sha256,
            )
            write_new(args.output, result)
            emit(result)
            return 0
        if args.command in {"prove-affine-intended-use", "prove-relativistic-frame"}:
            if args.command == "prove-affine-intended-use":
                from .affine_intended_use_native import certify_affine_intended_use as certify_case
            else:
                from .relativistic_frame_native import certify_relativistic_frame as certify_case

            if args.output.exists() or args.output.is_symlink():
                raise LanguageError("OUTPUT_EXISTS", f"choose a new output path: {args.output}")
            if args.output.resolve() in (args.proof_source.resolve(), args.proof_source.with_suffix(".olean").resolve()):
                raise LanguageError("PROOF_OUTPUT_PATH", "Use distinct paths for the proof, object and JSON receipt")
            result = certify_case(
                read(args.source, 1_000_000), read(args.request), adopted_source_sha256=args.source_sha256,
                adopted_request_sha256=args.request_sha256, attachments=scientific_attachments(args.attachment),
                binding=args.binding, installation=selected_lean(args), proof_path=args.proof_source,
            )
            write_new(args.output, result)
            emit(result)
            return 0
        if args.command == "review-analytical-worksheet":
            from scicert.core.errors import require
            from .analytical_worksheet import read_adopted_worksheet, review_adopted_worksheet
            from .compiler import canonical, decode_json

            interpretation = read(args.interpretation, 16_384)
            read_adopted_worksheet(interpretation, adopted_digest=args.interpretation_sha256)
            retained = decode_json(read(args.receipt)) if args.receipt is not None else None
            result = review_adopted_worksheet(
                interpretation, read(args.worksheet, 16_384), read(args.native_source, 16_384), read(args.inputs, 16_384),
                adopted_digest=args.interpretation_sha256, request_sha256=args.inputs_sha256,
            )
            if args.receipt is not None:
                require(canonical(retained) == canonical(result), "WORKSHEET_REVIEW_MISMATCH")
            write_new(args.output, result)
            emit(result)
            return workflow_exit(result["workflow"])
        if args.command == "review-relativity-observations":
            from io import BytesIO

            from scicert.core.codec import raw_digest
            from scicert.core.errors import require
            from scicert.policy.trust_snapshot import read_trust_snapshot

            from .df01_runtime_pair import SELECTION_LIMITS, review_author_observation_pair

            if args.output.exists() or args.output.is_symlink():
                raise LanguageError("OUTPUT_EXISTS", f"choose a new receipt path: {args.output}")
            selection = read(args.selection, SELECTION_LIMITS.bytes)
            require(raw_digest(selection) == args.selection_sha256, "DF06_AUTHOR_OBSERVATION_PAIR_SELECTION_PIN")
            trust_raw = read(args.trust)
            require(raw_digest(trust_raw) == args.trust_sha256, "DF06_AUTHOR_OBSERVATION_PAIR_TRUST_PIN")
            trust = read_trust_snapshot(BytesIO(trust_raw))
            originals = scientific_attachments(args.attachment)
            result = review_author_observation_pair(
                args.publication, selection, expected_selection_sha256=args.selection_sha256,
                original=originals.__getitem__, trust=trust, now=args.evaluation_time, max_age=args.max_age,
            )
            write_new(args.output, result)
            emit(result)
            return 0
        if args.command == "observe-relativity-publication":
            from scicert.core.codec import raw_digest
            from scicert.core.errors import require

            from .df01_publication import selected_certificate
            from .df01_runtime import CODE, POLICY_LIMITS, observe_publication, read_runtime_policy

            policy_raw = read(args.runtime_policy, POLICY_LIMITS.bytes)
            policy = read_runtime_policy(policy_raw, args.runtime_policy_sha256)
            retained_raw = read(args.receipt) if args.receipt is not None else None
            retained_pin = raw_digest(retained_raw) if retained_raw is not None else None
            require(retained_pin == policy["retained_certificate_sha256"], CODE + "_RETAINED_PIN")
            retained = (selected_certificate(decode_record(retained_raw), policy["publication_sha256"])
                        if retained_raw is not None else None)
            require(args.proof_environment_digest == policy["proof_environment_sha256"]
                    and args.lean_timeout == policy["limits"]["compiler_seconds"], CODE + "_INSTALLATION")
            output = args.output_directory.resolve()
            package = args.publication.parent.resolve()
            require(not args.output_directory.is_symlink() and not output.exists() and not output.is_relative_to(package)
                    and (args.proof_store is None or not args.proof_store.resolve().is_relative_to(package)),
                    CODE + "_OUTPUT")
            output.mkdir(parents=True, exist_ok=False)
            proof = output / "Certificate.lean"
            observation, certificate, measurements = observe_publication(
                args.publication, policy, retained=retained, installation=lambda: selected_lean(args, measure_compiler=True),
                proof_source=proof,
            )
            policy_path = output / "runtime-policy.json"
            write_bytes_new(policy_path, policy_raw)
            files = [policy_path]
            commands = output / "compiler-executions.json"
            write_new(commands, measurements)
            files.append(commands)
            if certificate is not None:
                result_path = output / "certificate.json"
                write_new(result_path, certificate)
                files.append(result_path)
            for path in (proof, proof.with_suffix(".olean")):
                if path.is_file():
                    files.append(path)
            observation["runtime_policy_sha256"] = args.runtime_policy_sha256
            observation["originals"] = {path.name: raw_digest(read(path)) for path in files}
            report = output / "observation.json"
            write_new(report, observation)
            emit({"status": observation["status"], "observation_sha256": raw_digest(read(report))})
            return 0 if observation["status"] == "SCOPED_CERTIFICATE_MEASURED" else 1
        if args.command in {"certify-relativity-publication", "replay-relativity-publication"}:
            from .df01_publication import certify_preparation, reopen_preparation, selected_certificate

            approved = args.publication_sha256
            retained = (selected_certificate(decode_record(read(args.receipt)), approved)
                        if args.command == "replay-relativity-publication" else None)
            arguments, options = reopen_preparation(args.publication, publication_sha256=approved)
            package = args.publication.parent.resolve()
            proof, result_path = args.proof_source.resolve(), args.output.resolve()
            if (result_path in (proof, proof.with_suffix(".olean")) or result_path.is_relative_to(package)
                    or proof.is_relative_to(package)):
                raise LanguageError("DF03_PREPARATION_PUBLICATION_OUTPUT", "Use fresh proof and receipt paths outside the publication")
            if args.output.exists() or args.output.is_symlink():
                raise LanguageError("OUTPUT_EXISTS", f"choose a new receipt path: {args.output}")
            result = certify_preparation(arguments, options, publication_sha256=approved,
                                         installation=selected_lean(args), proof_source=args.proof_source, retained=retained)
            write_new(args.output, result)
            emit(result)
            return 0
        if args.command in {"prepare-relativity-study", "publish-relativity-study",
                            "certify-relativity-study", "replay-relativity-study"}:
            from .df01_admission import prepare_relativity_study
            source, provider = read(args.source), read(args.logic_source)
            pins = {"provider_sha256": args.logic_source_sha256, "module_lock_sha256": args.module_lock_sha256}
            if args.request is None:
                if args.request_sha256 is not None or args.attachment:
                    raise LanguageError("DF01_STUDY_REQUEST", "Supply the original study request and its independent digest")
                lock = read(args.module_lock) if args.module_lock is not None else None
                result = prepare_relativity_study(source, provider, module_lock=lock, **pins)
            else:
                from .df01_study import prepare_study

                lock = read_selected_module_lock(args.module_lock, args.module_lock_sha256)
                if args.request_sha256 is None or lock is None:
                    raise LanguageError("DF01_STUDY_REQUEST", "Supply the selected request, module lock and both digests")
                call = (source, provider, lock, read(args.request))
                options = {**pins, "approved_request_sha256": args.request_sha256,
                           "originals": scientific_attachments(args.attachment)}
                if args.command == "prepare-relativity-study":
                    result = prepare_study(*call, **options)
                elif args.command == "publish-relativity-study":
                    from scicert.core.codec import raw_digest
                    from .df01_publication import MANIFEST, publish_preparation

                    result = publish_preparation(*call, **options, output=args.output)

                    emit({"status": result["status"], "publication_sha256": raw_digest(read(args.output / MANIFEST))})
                    return 0
                else:
                    from .df01_certificate import certify_study

                    if args.output.resolve() in (args.proof_source.resolve(), args.proof_source.with_suffix(".olean").resolve()):
                        raise LanguageError("PROOF_OUTPUT_PATH", "Use distinct paths for the proof, object and JSON receipt")
                    if args.output.exists() or args.output.is_symlink():
                        raise LanguageError("OUTPUT_EXISTS", f"choose a new receipt path: {args.output}")
                    retained = decode_record(read(args.receipt)) if args.command == "replay-relativity-study" else None
                    preparation = read(args.preparation) if args.preparation is not None else None
                    result = certify_study(*call, **options, installation=selected_lean(args),
                                           proof_source=args.proof_source, retained=retained,
                                           preparation_original=preparation,
                                           approved_preparation_sha256=args.preparation_sha256)
            write_new(args.output, result)
            emit(result)
            return 0
        if args.command == "explore-workflow":
            from scicert.campaign.exploratory_execution import (
                MAX_PUBLIC_INPUT_BYTES, MAX_SOURCE_BYTES, execute_exploratory_model_revisions,
                read_adopted_exploratory_protocol,
            )
            from scicert.core.codec import raw_digest
            from scicert.core.errors import require
            from .compiler import canonical, decode_json

            protocol_raw = read(args.protocol)
            protocol = read_adopted_exploratory_protocol(protocol_raw, adopted_digest=args.protocol_digest)
            first, revised = protocol["revisions"]
            selections = (
                (args.first_source, first["source"], MAX_SOURCE_BYTES),
                (args.revised_source, revised["source"], MAX_SOURCE_BYTES),
                (args.public_input, protocol["evidence"]["original"], MAX_PUBLIC_INPUT_BYTES),
            )
            originals = {}
            for path, pin, limit in selections:
                raw = read(path, limit)
                require(raw_digest(raw) == pin, "EXPLORATORY_ORIGINAL")
                originals[pin] = raw
            retained = decode_json(read(args.receipt)) if args.receipt is not None else None
            result = execute_exploratory_model_revisions(
                protocol_raw, adopted_digest=args.protocol_digest, originals=originals,
            )
            if args.receipt is not None:
                require(canonical(retained) == canonical(result), "EXPLORATORY_REPLAY_MISMATCH")
            write_new(args.output, result)
            emit(result)
            for row in result["revisions"]:
                status = workflow_exit(row["workflow"])
                if status:
                    return status
            return 0
        if args.command == "publish-moving-box-ensemble":
            from .moving_box_ensemble_publication import publish_moving_box_ensemble

            manifest = publish_moving_box_ensemble(
                read(args.source, 1_000_000), read(args.request),
                adopted_source_sha256=args.source_sha256, adopted_request_sha256=args.request_sha256,
                binding=args.binding, attachments=scientific_attachments(args.attachment),
                output=args.output_directory,
            )
            emit(manifest)
            return 0
        if args.command == "review-moving-box-ensemble":
            from .moving_box_ensemble_publication import review_moving_box_ensemble_publication

            result = review_moving_box_ensemble_publication(
                args.manifest, adopted_manifest_sha256=args.manifest_sha256,
                adopted_source_sha256=args.source_sha256, adopted_request_sha256=args.request_sha256,
                binding=args.binding,
            )
            write_new(args.output, result)
            emit(result)
            return 0
        if args.command == "publish-moving-box-ensemble-proof-inputs":
            from scicert.core.errors import require
            from .moving_box_ensemble_publication import publish_moving_box_ensemble_proof_inputs
            from .stochastic import MAX_SUPPORT

            require(len(args.case_source) <= MAX_SUPPORT
                    and len({row[0] for row in args.case_source}) == len(args.case_source),
                    "MOVING_BOX_ENSEMBLE_PUBLICATION_CASE_SOURCE_ROSTER")
            result = publish_moving_box_ensemble_proof_inputs(
                args.manifest, adopted_manifest_sha256=args.manifest_sha256,
                adopted_source_sha256=args.source_sha256, adopted_request_sha256=args.request_sha256,
                binding=args.binding, history_binding=args.history_binding,
                case_sources={case: (read(Path(file), 1_000_000), pin) for case, file, pin in args.case_source},
                output=args.output_directory,
            )
            emit(result)
            return 0
        if args.command == "review-moving-box-ensemble-proof-inputs":
            from scicert.core.errors import require
            from .moving_box_ensemble_publication import review_moving_box_ensemble_proof_inputs
            from .stochastic import MAX_SUPPORT

            selected = dict(args.case_source)
            require(len(selected) == len(args.case_source) <= MAX_SUPPORT,
                    "MOVING_BOX_ENSEMBLE_PUBLICATION_CASE_SOURCE_ROSTER")
            history_installation = None
            if any(value is not None for value in (
                args.history_lean, args.history_lean_dependencies, args.history_proof_store,
                args.history_proof_environment_root, args.history_proof_environment_manifest,
                args.history_proof_environment_digest, args.history_owned_library, args.history_owned_library_digest,
            )):
                require(args.history_correspondence and args.history_lean is not None
                        and args.history_proof_store is not None and args.history_proof_environment_digest is not None,
                        "MOVING_BOX_ENSEMBLE_PUBLICATION_NATIVE_HISTORY_APPROVAL")
                require(not args.output.exists() and not args.output.is_symlink(), "OUTPUT_EXISTS")
                history_installation = selected_lean(args, prefix="history-")
            result = review_moving_box_ensemble_proof_inputs(
                args.manifest, adopted_proof_manifest_sha256=args.proof_manifest_sha256,
                adopted_proof_request_sha256=args.proof_request_sha256,
                adopted_manifest_sha256=args.ensemble_manifest_sha256, adopted_source_sha256=args.source_sha256,
                adopted_request_sha256=args.request_sha256, binding=args.binding,
                history_binding=args.history_binding, case_source_digests=selected,
                include_history_correspondence=args.history_correspondence, history_installation=history_installation,
            )
            write_new(args.output, result)
            emit(result)
            return 0
        if args.command == "prepare-moving-box-intended-use":
            from scicert.core.codec import decode, raw_digest
            from scicert.core.errors import require
            from scicert.numerics.moving_box_intended_use import produce_moving_box_intended_use

            request = read(args.request)
            require(raw_digest(request) == args.request_sha256, "MOVING_BOX_INTENDED_USE_REQUEST")
            packet = produce_moving_box_intended_use(
                request, adopted_digest=args.request_sha256,
                attachments=scientific_attachments(args.attachment, total_limit=MAX_WIRE_BYTES - len(request)),
            )
            report = decode(packet)
            write_bytes_new(args.output, packet)
            emit({"status": report["status"], "request_sha256": args.request_sha256,
                  "packet_sha256": raw_digest(packet)})
            return 0
        if args.command == "review-moving-box-intended-use":
            from scicert.core.codec import raw_digest
            from scicert.core.errors import require
            from .moving_box_intended_use_native import review_intended_use

            source, request, packet = (read(getattr(args, role)) for role in ("source", "request", "packet"))
            named = {role + "_sha256": getattr(args, role + "_sha256") for role in ("source", "request", "packet")}
            require(tuple(named.values()) == tuple(map(raw_digest, (source, request, packet))),
                    "NATIVE_MOVING_BOX_INTENDED_USE_ORIGINALS")
            require(args.lean is not None and args.proof_store is not None and args.proof_environment_digest is not None,
                    "NATIVE_MOVING_BOX_INTENDED_USE_PROOF_STORE")
            require(not args.output.exists() and not args.output.is_symlink(), "OUTPUT_EXISTS")
            result = review_intended_use(
                source, request, packet, **named, binding=args.binding, installation=selected_lean(args),
                attachments=scientific_attachments(args.attachment, total_limit=MAX_WIRE_BYTES - len(request) - len(packet)),
            )
            write_new(args.output, result)
            emit(result)
            return 0 if result["status"] == "CONDITIONAL_INTENDED_USE_BOUND" else 3
        if args.command == "review-physical-affine-static":
            from scicert.core.codec import raw_digest
            from scicert.core.errors import require
            from .physical_affine_native import review_static

            source, request = read(args.source, 1_000_000), read(args.request)
            require((args.source_sha256, args.request_sha256) == (raw_digest(source), raw_digest(request)),
                    "NATIVE_PHYSICAL_AFFINE_STATIC_ORIGINALS")
            require(args.lean is not None and args.proof_store is not None and args.proof_environment_digest is not None,
                    "NATIVE_PHYSICAL_AFFINE_STATIC_PROOF_STORE")
            require(not args.output.exists() and not args.output.is_symlink(), "OUTPUT_EXISTS")
            result = review_static(
                source, request, source_sha256=args.source_sha256, request_sha256=args.request_sha256,
                binding=args.binding, installation=selected_lean(args),
            )
            write_new(args.output, result)
            emit(result)
            return 0 if result["status"] == "LOCAL_DECISION_VERIFIED" else 3
        if args.command in ("publish-static-schedule", "review-static-schedule"):
            from scicert.core.codec import raw_digest
            from .static_schedule_publication import MANIFEST, publish_static_schedule, review_static_schedule_publication

            options = {"source_sha256": args.source_sha256, "selection_sha256": args.selection_sha256,
                       "method_sha256": args.method_sha256, "binding": args.binding}
            if args.command == "publish-static-schedule":
                manifest = publish_static_schedule(read(args.source, 1_000_000), read(args.selection), read(args.method),
                                                   output=args.output_directory, **options)
                emit({"manifest_sha256": raw_digest(read(args.output_directory / MANIFEST)), **manifest})
            else:
                result = review_static_schedule_publication(args.manifest, publication_sha256=args.manifest_sha256,
                                                            **options)
                write_new(args.output, result)
                emit(result)
            return 0
        if args.command in ("publish-temporal-schedule", "review-temporal-schedule"):
            from scicert.core.codec import raw_digest
            from .temporal_schedule_publication import (
                MANIFEST, publish_temporal_schedule, review_temporal_schedule_publication,
            )

            options = {"source_sha256": args.source_sha256, "selection_sha256": args.selection_sha256,
                       "method_sha256": args.method_sha256, "report_sha256": args.report_sha256,
                       "binding": args.binding}
            if args.command == "publish-temporal-schedule":
                manifest = publish_temporal_schedule(
                    read(args.source, 1_000_000), read(args.selection), read(args.method), read(args.report),
                    attachments=scientific_attachments(args.attachment), output=args.output_directory, **options,
                )
                emit({"manifest_sha256": raw_digest(read(args.output_directory / MANIFEST)), **manifest})
            else:
                result = review_temporal_schedule_publication(
                    args.manifest, publication_sha256=args.manifest_sha256, **options,
                )
                write_new(args.output, result)
                emit(result)
            return 0
        if args.command == "review-runtime-transitions":
            from scicert.core.codec import canonical
            from scicert.evidence.geolean_handoff_common import LIMITS as REVIEW_LIMITS
            from scicert.evidence.runtime_transition_review import review_from_installed_paths

            result = review_from_installed_paths(args)
            encoded = canonical(result, REVIEW_LIMITS)
            write_bytes_new(args.output, encoded)
            emit(result)
            return 0
        if args.command == "run-adaptive-refinement":
            from scicert.core.codec import canonical
            from scicert.evidence.geolean_handoff_common import LIMITS as REVIEW_LIMITS
            from scicert.evidence.runtime_transition_review import run_adaptive_from_installed_paths

            if args.output.exists() or args.output.is_symlink():
                raise LanguageError("OUTPUT_EXISTS", f"choose a new output path: {args.output}")
            result = run_adaptive_from_installed_paths(args)
            write_bytes_new(args.output, canonical(result, REVIEW_LIMITS))
            emit(result)
            return 0 if result["status"] == "SUCCESS" else 3
        if args.command in ("prepare-physical-dispatch-resolution", "reconcile-physical-dispatch"):
            from scicert.core.codec import canonical
            from scicert.evidence.geolean_handoff_common import LIMITS as REVIEW_LIMITS
            from scicert.evidence.physical_interaction_dispatch import review_dispatch_from_installed_paths

            if args.output.exists() or args.output.is_symlink():
                raise LanguageError("OUTPUT_EXISTS", f"choose a new output path: {args.output}")
            result = review_dispatch_from_installed_paths(args)
            write_bytes_new(args.output, canonical(result, REVIEW_LIMITS))
            emit(result)
            return 0
        if args.command in ("prepare-manuscript-target", "prepare-manuscript-kernel", "stage-manuscript-kernel",
                            "audit-manuscript-kernel"):
            from scicert.core.codec import canonical
            from scicert.evidence.formal_manuscript_adoption import prepare_from_installed_paths
            from scicert.evidence.geolean_handoff_common import LIMITS as REVIEW_LIMITS

            result = prepare_from_installed_paths(args)
            if args.command in {"prepare-manuscript-target", "prepare-manuscript-kernel"}:
                write_bytes_new(args.output, canonical(result, REVIEW_LIMITS))
            emit(result)
            return 0
        if args.command == "publish-staged-history-inputs":
            from scicert.core.codec import raw_digest
            from scicert.core.errors import require
            from scicert.evidence.staged_history_publication import MANIFEST, publish

            raw_source, request = read(args.source, 1_000_000), read(args.request)
            require(raw_digest(raw_source) == args.source_digest and raw_digest(request) == args.request_digest,
                    "STAGED_HISTORY_PUBLICATION_INPUT_PIN")
            manifest = publish(raw_source, request, binding=args.binding, attachments=scientific_attachments(args.attachment),
                               dependencies=tuple(read(path, 1_000_000) for path in args.dependency), output=args.output_directory)
            emit({"proof_request_sha256": manifest["proof_request_sha256"],
                  "publication_sha256": raw_digest(read(args.output_directory / MANIFEST))})
            return 0
        if args.command == "prepare-competing-history-transport":
            from scicert.evidence.geolean_family_transport import prepare

            originals = scientific_attachments(args.attachment)
            record = prepare(read(args.adoption), args.adoption_digest, originals.__getitem__)
            write_new(args.output, record)
            return 0
        if args.command == "publish-competing-history-proof-inputs":
            from scicert.core.codec import raw_digest
            from scicert.evidence.geolean_family_transport_intake import MANIFEST, publish_return_material

            originals = scientific_attachments(args.attachment)
            manifest = publish_return_material(
                read(args.adoption), args.adoption_digest, originals.__getitem__,
                declaration=args.claim_declaration, output=args.output_directory,
            )
            emit({"publication_sha256": raw_digest(read(args.output_directory / MANIFEST)),
                  "proof_input_sha256": manifest["proof_input_sha256"]})
            return 0
        if args.command == "intake-competing-history-geolean":
            from io import BytesIO
            from scicert.core.codec import raw_digest
            from scicert.core.errors import require
            from scicert.evidence.geolean_family_transport_intake import review
            from scicert.policy.trust_snapshot import read_trust_snapshot

            trust_raw = read(args.trust)
            require(raw_digest(trust_raw) == args.trust_sha256, "HISTORY_TRANSPORT_INTAKE_TRUST")
            trust = read_trust_snapshot(BytesIO(trust_raw))
            originals = scientific_attachments(args.attachment)
            receipt = review(
                read(args.adoption), read(args.selection), args.selection_sha256, originals.__getitem__,
                trust=trust, now=args.evaluation_time, max_age=args.max_age,
            )
            write_new(args.output, receipt)
            return 0
        if args.command == "packages":
            from scicert.packages import CATALOG
            emit(CATALOG.describe())
            return 0
        if args.command == "package-manifest":
            from .modules import source_digest
            from .source_package import author_manifest
            raw = author_manifest(args.module, args.version, search_roots=args.package_root)
            write_bytes_new(args.output, raw)
            emit({"name": args.module, "version": args.version, "manifest_sha256": source_digest(raw)})
            return 0
        if args.command == "package-build":
            from .modules import source_digest
            from .source_package import host_build_artifact
            raw = host_build_artifact()
            write_bytes_new(args.output, raw)
            emit({"build_sha256": source_digest(raw)})
            return 0
        if args.command == "capabilities":
            from .registry import editor_metadata, manual, registry

            options = dict(profile=args.profile, command=args.selected_command, parser=command_parser)
            if args.editor:
                emit(editor_metadata(**options))
            elif args.manual:
                sys.stdout.write(manual(registry(**options)))
            elif args.profile is not None or args.selected_command is not None:
                emit(registry(**options))
            else:
                emit(capabilities(parser=command_parser))
            return 0
        if args.command == "grammar":
            from importlib.resources import files

            from scicert.core.codec import raw_digest

            grammar = files("scicert").joinpath("spec", "scientific-language.ebnf").read_bytes()
            identity = raw_digest(grammar)
            if args.expected_sha256 is not None and identity != args.expected_sha256:
                raise LanguageError("LANGUAGE_GRAMMAR_DIGEST", "The packaged grammar differs from the selected digest")
            write_bytes_new(args.output, grammar)
            emit({"grammar_sha256": identity, "bytes": len(grammar)})
            return 0
        if args.command == "new":
            from .authoring import TEMPLATES, study_starter
            from .question_authoring import question_view

            if args.list:
                if args.module or args.output or args.template:
                    raise LanguageError("STUDY_TEMPLATE", "use new --list alone to discover templates")
                choices = {name: info[2] for name, info in TEMPLATES.items()}
                if args.json:
                    emit(choices)
                else:
                    for name, description in choices.items():
                        print(f"{name:16} {description}")
                return 0
            if not args.module or not args.output:
                raise LanguageError("STUDY_TEMPLATE", "supply MODULE and --output FILE, or use new --list")
            source, summary = study_starter(args.module, template_name=args.template or "water-balance")
            write_bytes_new(args.output, source)
            if "questions" in summary and not args.json:
                print(f"Wrote {args.output}")
                print(question_view(parse(source), summary["questions"]))
            else:
                emit(summary)
            return 0
        if args.command == "propose-composed-request":
            from .authoring import propose_composed_request
            from .modules import MAX_SOURCE_BYTES

            lock = read_selected_module_lock(args.module_lock, args.module_lock_sha256)
            request, summary = propose_composed_request(
                read(args.source, MAX_SOURCE_BYTES), tuple(read(path, MAX_SOURCE_BYTES) for path in args.dependency),
                module_lock=lock,
            )
            write_bytes_new(args.output, request)
            emit(summary)
            return 0
        if args.command == "prepare-composed-host-selection":
            from .api import prepare_composed_host_selection
            from .modules import MAX_SOURCE_BYTES
            from .workflow_host import TRUST_BYTE_LIMIT

            selection, summary = prepare_composed_host_selection(
                read(args.source, MAX_SOURCE_BYTES), read(args.request),
                dependencies=tuple(read(path, MAX_SOURCE_BYTES) for path in args.dependency),
                trust_raw=read(args.trust, TRUST_BYTE_LIMIT), expected_request_sha256=args.request_sha256,
                expected_trust_sha256=args.trust_sha256, now=args.evaluation_time, max_age=args.max_age,
            )
            write_bytes_new(args.output, selection)
            emit(summary)
            return 0
        if args.command == "prepare-notebook-review":
            from .authoring import prepare_notebook_assessment

            source, summary = prepare_notebook_assessment(
                read(args.selection), selection_sha256=args.selection_sha256,
                module_name=args.module, originals=scientific_attachments(args.attachment),
            )
            write_bytes_new(args.output, source)
            emit(summary)
            return 0
        if args.command == "prepare-original-assessment":
            from .authoring import ASSESSMENT_BINDING_LIMIT, ASSESSMENT_REQUEST_BYTES, prepare_original_assessment

            paths = _named_scientific_requests(args.request, label="PATH")
            pins = _named_scientific_requests(args.request_sha256, label="SHA256")
            if paths.keys() != pins.keys() or len(paths) > ASSESSMENT_BINDING_LIMIT:
                raise LanguageError("ORIGINAL_ASSESSMENT_REQUESTS", "Select one original request and digest per binding")
            source, summary = prepare_original_assessment(
                {name: read(path, ASSESSMENT_REQUEST_BYTES) for name, path in paths.items()},
                expected_request_sha256s=pins, module_name=args.module, route=args.route,
            )
            write_bytes_new(args.output, source)
            emit(summary)
            return 0
        if args.command == "review-supplied-result":
            from scicert.core.budget import Limits as VerificationLimits
            from scicert.core.codec import canonical, raw_digest
            from scicert.core.errors import require
            from scicert.evidence.native_graph_originals import publish_originals_directory
            from .supplied_result import MARKER, review_supplied_result

            if args.prepare_only:
                require(all(getattr(args, option) is None for option in (
                    "lean", "lean_dependencies", "proof_store", "proof_environment_root", "proof_environment_manifest",
                    "proof_environment_digest", "owned_library", "owned_library_digest",
                )), "SUPPLIED_SOLVER_REVIEW_MODE", "Native options apply only to a native review")
                backend = None
            else:
                require(args.lean is not None and args.proof_store is not None, "SUPPLIED_SOLVER_REVIEW_BACKEND",
                        "Supply the approved Lean environment and proof store, or choose --prepare-only")
                backend = selected_lean(args)
            replay = (read(args.replay[0]), args.replay[1]) if args.replay else None
            manifest, originals = review_supplied_result(
                read(args.selection), read(args.source), read(args.request), selected_sha256=args.selection_sha256,
                proof_backend=backend, replay=replay, limits=VerificationLimits(seconds=args.verification_seconds),
            )
            marker = canonical(manifest)
            publish_originals_directory(args.output, MARKER, marker, originals)
            emit({"status": manifest["status"], "manifest_sha256": raw_digest(marker)})
            return 3 if manifest["status"] == "CHECKER_NOT_ESTABLISHED" else 0
        if args.command == "format":
            from .formatter import format_source
            sys.stdout.write(format_source(read(args.source, 1_000_000)))
            return 0
        if args.command == "inspect":
            if args.record_sha256 is not None or args.record_format is not None:
                if not args.record_sha256 or not args.record_format:
                    raise LanguageError("MIGRATION_SELECTION",
                                        "Supply --record-format and --record-sha256 together before inspection.")
                from .api import inspect_compatibility
                emit(inspect_compatibility(read(args.artifact), expected_sha256=args.record_sha256,
                                           expected_format=args.record_format))
                return 0
            record = decode_record(read(args.artifact))
            from .answers import ASSESSMENT, NATIVE_ASSESSMENT, inspect_answers
            if record.get("format") in (ASSESSMENT, NATIVE_ASSESSMENT):
                emit(inspect_answers(record))
                return 0
            from .api import FORMAT as workflow_format, inspect_workflow
            from .workflow_native import FORMAT as composed_native_format
            if record.get("format") in (workflow_format, composed_native_format):
                emit(inspect_workflow(record))
                return 0
            from .df01_publication import CERTIFICATE as published_certificate
            from .supplied_result import FORMAT as supplied_solver_review
            if record.get("format") not in {
                supplied_solver_review, REFUSAL_FORMAT,
                published_certificate, "scicert-typed-source/1", "scicert-source-execution/1", "scicert-language-certificate/1",
                SCIENTIFIC_INSPECTION_FORMAT, SCIENTIFIC_VERIFICATION_FORMAT,
            }:
                raise LanguageError("RECEIPT_FORMAT", "unknown typed-source, execution, certificate or scientific format")
            if record["format"] == REFUSAL_FORMAT:
                record = validate_refusal(record)
            if record["format"] == "scicert-language-certificate/1":
                from .certificates import decode_artifact
                record = decode_artifact(record)
            emit({"status": "INSPECTED", "format": record["format"], "record": record,
                  "record_only": True, "verification_performed": False, "replay_performed": False})
            return record_exit(record)
        if args.command == "diff":
            from .modules import MAX_SOURCE_BYTES
            from .source_review import diff_sources

            def supplied_inputs(path):
                if path is None:
                    return None
                raw = read(path)
                return raw, json_document(raw)

            comparison = diff_sources(
                read(args.before, MAX_SOURCE_BYTES),
                read(args.after, MAX_SOURCE_BYTES),
                preview=args.preview or args.why is not None,
                before_dependencies=tuple(read(path, MAX_SOURCE_BYTES) for path in args.before_dependency),
                after_dependencies=tuple(read(path, MAX_SOURCE_BYTES) for path in args.after_dependency),
                before_inputs=supplied_inputs(args.before_inputs),
                after_inputs=supplied_inputs(args.after_inputs),
                before_lock=read_selected_module_lock(
                    args.before_module_lock, args.before_module_lock_sha256, prefix="before-",
                ),
                after_lock=read_selected_module_lock(
                    args.after_module_lock, args.after_module_lock_sha256, prefix="after-",
                ),
            )
            if args.why is None:
                emit(comparison)
            else:
                from .edit_dependencies import explain_change
                impact = comparison["evidence_impact"]
                path = explain_change(impact, args.why)
                emit({"impact": impact["identity"], "path": path, "receipt_reusable": False,
                      "requires_readoption": impact["requires_readoption"], "execution_authorized": False})
            return 0
        if args.command == "diagnose":
            from .modules import MAX_SOURCE_BYTES
            from .source_review import diagnose_source
            from .diagnostic_report import render

            source = read(args.source, MAX_SOURCE_BYTES)
            lock = read_selected_module_lock(args.module_lock, args.module_lock_sha256)
            report = diagnose_source(source, dependencies=(read(p, MAX_SOURCE_BYTES) for p in args.dependency),
                                     expected_lock=lock)
            if args.json:
                emit(report)
            else:
                note_result(report, "result")
                print(render(report))
            return 2 if report["status"] == "SOURCE_REFUSED" else 0
        if args.command == "explain":
            if (args.claim is not None or args.claim_json) and (
                args.source is None or args.claim is None or args.expanded or args.library or args.library_json
            ):
                raise LanguageError("SCI_RSI_CLAIM_EXPLAIN_SCOPE", "Use --source FILE --claim NAME for a claim explanation")
            if args.source is not None:
                from .modules import MAX_SOURCE_BYTES
                from .source_review import explain_source

                source = read(args.source, MAX_SOURCE_BYTES)
                dependencies = tuple(read(path, MAX_SOURCE_BYTES) for path in args.dependency)
                lock = read_selected_module_lock(args.module_lock, args.module_lock_sha256)
                if args.claim is not None:
                    from .scientific_claim_explanation import explain_scientific_claim, render_scientific_claim_explanation

                    report = explain_scientific_claim(
                        source, None, args.claim, dependencies=dependencies, expected_lock=lock)
                    if args.claim_json:
                        emit(report)
                    else:
                        print(render_scientific_claim_explanation(report))
                    return 0
                if args.library or args.library_json:
                    from .source_library import catalogue, describe_library
                    catalog = catalogue(source, dependencies=dependencies, expected_lock=lock)
                    if args.library_json:
                        emit(catalog)
                    else:
                        print(describe_library(catalog))
                    return 0
                view = explain_source(source, dependencies=dependencies, expected_lock=lock, expanded=args.expanded)
                print(view, end="" if args.expanded else "\n")
                return 0
            if args.library or args.library_json:
                raise LanguageError("LIBRARY_SOURCE", "use a library view with --source FILE")
            if args.expanded:
                raise LanguageError("QUESTION_SOURCE", "use --expanded with --source FILE")
            if args.dependency:
                raise LanguageError("EXPLAIN_DEPENDENCY", "Use --source with original dependency files")
            if args.module_lock is not None or args.module_lock_sha256 is not None:
                raise LanguageError("MODULE_LOCK_SELECTION", "Use --source with a selected module lock")
            explainers = getattr(args, "_receipt_explainers", {})
            record = decode_record(read(args.receipt), diagnostic_formats=explainers)
            if record.get("format") == REFUSAL_FORMAT:
                record = validate_refusal(record)
                work = record["work"]
                print(f"Recorded {record['outcome']} at {record['failed_stage']} ({record['diagnostic']['code']})")
                print(f"Source {record['source_sha256']}  Binding {record['binding']}")
                print(f"Steps completed {work['completed_steps']} of {work['attempted_steps']} attempted")
                print(f"Calls attempted {work['attempted_calls']}")
                print(f"Events attempted {work['attempted_events']}, observed {work['observed_events']}, "
                      f"retained {work['retained_events']}")
                print("Read-only inspection. No result or verification authority is available from this record.")
                print("Use replay with the original source, dependencies and --inputs to reconstruct the attempt.")
                if record["execution_identity"] is not None:
                    print("Replay compares the original execution identity. The output failure remains historical.")
                return 1
            from .df01_publication import CERTIFICATE as published_certificate, explain_publication_certificate
            if record.get("format") == published_certificate:
                print(explain_publication_certificate(record))
                return 0
            if type(record.get("format")) is str and record["format"] in explainers:
                return explainers[record["format"]](record)
            from .df01_certificate import FORMAT as relativity_certificate, PREPARATION as relativity_preparation, explain_record
            if record.get("format") in (relativity_certificate, relativity_preparation):
                print(explain_record(record))
                return 0
            from .answers import ASSESSMENT, NATIVE_ASSESSMENT, inspect_answers
            if record.get("format") in (ASSESSMENT, NATIVE_ASSESSMENT):
                summary = inspect_answers(record)
                print(f"Recorded scientific answer comparison {summary['status']}")
                for binding, proof in summary.get("native_references", {}).items():
                    print(f"  Native reference {binding} {proof['status']}")
                for name, row in summary["slots"].items():
                    print(f"{name} {row['outcome']} ({row['reason']})")
                    print("  Submitted", json.dumps(row["submitted"], ensure_ascii=False))
                    print("  Reference", json.dumps(row["reference"], ensure_ascii=False))
                return 0
            from .api import FORMAT as workflow_format, inspect_workflow
            from .workflow_native import FORMAT as composed_native_format, explain_composed_native_review
            if record.get("format") == composed_native_format:
                print(explain_composed_native_review(record))
                return 0
            if record.get("format") == workflow_format:
                summary = inspect_workflow(record)
                print(f"Recorded workflow {summary['status']} ({summary['profile']})")
                selected = summary.get("recorded_host_selection")
                if selected is not None:
                    print(f"Recorded host selection: {selected['selection_sha256']}")
                    print(f"Recorded host trust snapshot: {selected['trust_snapshot_sha256']}")
                for name in ("author", "admit", "compile", "execute", "verify", "replay"):
                    layer = summary["layers"][name]
                    print(f"{name}: {layer['status']} ({layer['verdict']})")
                    diagnostic = layer.get("diagnostic")
                    if isinstance(diagnostic, dict):
                        print(f"  {diagnostic.get('code')}: {diagnostic.get('message')}")
                        related = diagnostic.get("related")
                        if isinstance(related, list) and related:
                            print("    Source", _source_location(diagnostic, {}))
                            for site in related:
                                print("    Related source", _source_location(site, {}))
                for name, outcome in summary["outcomes"].items():
                    verdict = f" ({outcome['verdict']})" if "verdict" in outcome else ""
                    print(f"{name} outcome: {outcome['status']}{verdict}")
                for name, evidence in summary["outcomes"]["formal"].get("recorded_native_bindings", {}).items():
                    print(f"  {name} recorded conditional kernel evidence")
                    print(f"    Scope {json.dumps(evidence['scope'], sort_keys=True)}")
                    print(f"    Selected request {evidence['request_sha256']}")
                    print(f"    Proof environment {evidence['environment_sha256']}")
                for name, finding in summary["outcomes"]["statistical"]["findings"].items():
                    print(f"  {name} {finding['study_sampling']} sampling, declared total risk {finding['risk_total']}")
                    print(f"  Coverage scope {finding['coverage_scope']}")
                for name, finding in summary["results"].items():
                    print(f"{name}: {finding.get('status', 'See recorded finding')}")
                    if finding.get("empirical_decision"):
                        print(f"  Empirical decision: {finding['empirical_decision']}")
                interpretation = summary["interpretation"]
                print(f"Intake outcome: {interpretation['intake']['disposition']}")
                for name, claim in interpretation["claims"].items():
                    print(f"{name} recorded claim outcome: {claim['disposition']}")
                    if claim["request_sha256"] is not None:
                        print(f"  Original request {claim['request_sha256']}")
                    if claim["conclusion"] is not None:
                        print("  Recorded conclusion " + json.dumps(claim["conclusion"], sort_keys=True))
                    for item in claim["unresolved"]:
                        detail = {key: value for key, value in item.items() if key != "next"}
                        print(f"  Unresolved {json.dumps(detail, sort_keys=True)} {item['next']}")
                print("Limitations:")
                for limitation in summary["limitations"]:
                    print(f"  - {limitation}")
                print("Use replay-workflow with the original source, requests and attachments to verify this receipt.")
                return 0
            if record.get("format") == "scicert-source-execution/1":
                print(f"Recorded execution outcome: {record.get('outcome')}")
                print(f"Source: {record.get('source_sha256')}")
                print(f"Binding: {record.get('binding')}; steps: {record.get('steps')}")
                print("Exact result: " + json.dumps(record.get("value"), sort_keys=True))
                if record.get("diagnostic"):
                    print("Diagnostic: " + json.dumps(record["diagnostic"], sort_keys=True))
            elif record.get("format") == "scicert-language-certificate/1":
                from .certificates import decode_artifact
                record = decode_artifact(record)
                verification = record.get("verification", {})
                if not isinstance(verification, dict):
                    raise LanguageError("RECEIPT_FORMAT", "malformed certificate verification record")
                print(f"Recorded certificate status: {verification.get('status')}")
                print("This profile joins a scalar numerical error bound with a bounded-IID mean guarantee.")
                print("Source and observed arithmetic correspondence are checked by the host implementation.")
                print("Sampling independence, support, common expectation, and physical adequacy require separate evidence.")
            else:
                raise LanguageError("RECEIPT_FORMAT", "unknown receipt format")
            print("This explanation reads a record; use replay to recheck its source and evidence.")
            print("Full language conformance, verified compilation, scientific qualification and RSI eligibility are not established.")
            return 0
        if args.command in {"inspect-scientific", "verify-scientific"}:
            from .scientific import bind_source, verify_module
            source = read(args.source, 1_000_000)
            dependencies = tuple(read(path, 1_000_000) for path in args.dependency)
            binding = bind_source(source, dependencies=dependencies)
            if args.command == "inspect-scientific":
                result = scientific_inspection(binding)
            else:
                options = dict(attachments=attachment_reader(args.attachment),
                               requests=request_reader(args.request))
                if args.artifact:
                    from .api import verify_compiled
                    checked = verify_compiled(source, read(args.artifact), dependencies=dependencies, **options)
                else:
                    checked = verify_module(binding, **options)
                result = scientific_verification(binding, checked)
            if args.output is not None:
                write_new(args.output, result)
            emit(result)
            return 0 if args.command == "inspect-scientific" else scientific_exit(result)
        if args.command in {"prove-qubit-claim", "replay-qubit-claim"}:
            from .certificates import decode_diagnostic_document
            from .qubit_claims import MAX_SOURCE_BYTES, prove_claim
            if args.output.exists() or args.output.is_symlink():
                raise LanguageError("OUTPUT_EXISTS", f"choose a new receipt path: {args.output}")
            if args.output.resolve() in (args.proof_source.resolve(), args.proof_source.with_suffix(".olean").resolve()):
                raise LanguageError("PROOF_OUTPUT_PATH", "Use distinct paths for the proof, object and JSON receipt")
            replay = ({"receipt": decode_diagnostic_document(read(args.receipt))}
                      if args.command == "replay-qubit-claim" else {})
            result = prove_claim(
                read(args.source, MAX_SOURCE_BYTES), adopted_digest=args.source_digest,
                installation=selected_lean(args), proof_source=args.proof_source, **replay,
            )
            write_new(args.output, result)
            emit(result)
            return 0
        if args.command == "verify-qubit-shots":
            from scicert.evidence.qubit_independence import LIMITS as INDEPENDENCE_LIMITS
            from scicert.evidence.qubit_preparation import LIMITS as PREPARATION_LIMITS
            from scicert.evidence.qubit_shots import DOCUMENT_LIMITS, SMALL_LIMITS, decode_shot_trust, verify_shot_log
            from .qubit_claims import MAX_SOURCE_BYTES

            result = verify_shot_log(
                read(args.source, MAX_SOURCE_BYTES), read(args.plan, SMALL_LIMITS.bytes),
                read(args.log, DOCUMENT_LIMITS.bytes), read(args.attestation, SMALL_LIMITS.bytes),
                read(args.signature, 64), adopted_plan=args.plan_digest,
                trust=decode_shot_trust(read(args.trust_snapshot, SMALL_LIMITS.bytes)),
                now=args.evaluation_time, max_age=args.max_age,
                preparation_evidence=(read(args.preparation_evidence, PREPARATION_LIMITS.bytes)
                                      if args.preparation_evidence is not None else None),
                independence_evidence=(read(args.independence_evidence, INDEPENDENCE_LIMITS.bytes)
                                       if args.independence_evidence is not None else None),
            )
            write_new(args.output, result)
            emit(result)
            return 0
        if args.command == "lock-modules":
            from .modules import MAX_MODULES, MAX_SOURCE_BYTES, _canonical_artifact, resolve, source_digest

            if len(args.dependency) >= MAX_MODULES:
                raise LanguageError("MODULE_RESOURCE_LIMIT", "too many declared modules")
            resolution = resolve(read(args.source, MAX_SOURCE_BYTES),
                                 (read(path, MAX_SOURCE_BYTES) for path in args.dependency))
            published = _canonical_artifact(resolution.lock)
            write_bytes_new(args.output, published)
            emit({"status": "LOCK_PREPARED", "source_sha256": resolution.root.source_sha256,
                  "module_lock_original_sha256": source_digest(published),
                  "scientific_qualification_established": False})
            return 0
        if not getattr(args, "_direct_source", False):
            raise LanguageError("CLI_DISPATCH", "No language handler selected for this command")
        source = read(args.source, 1_000_000)
        if args.command in {
            "prepare-compilation-proof", "prove-compilation", "replay-compilation-proof",
        }:
            from .compiler_native import certify_native, prepare_native, replay_native

            if args.output.exists() or args.output.is_symlink():
                raise LanguageError("OUTPUT_EXISTS", f"choose a new receipt path: {args.output}")
            if args.command != "prepare-compilation-proof":
                proof_paths = (args.proof_source.resolve(), args.proof_source.with_suffix(".olean").resolve())
                if args.output.resolve() in proof_paths:
                    raise LanguageError("PROOF_OUTPUT_PATH", "Use distinct paths for the proof, object and JSON receipt")
            from .modules import MAX_LOCK_BYTES, MAX_SOURCE_BYTES
            lock = None
            if args.module_lock_sha256 is not None:
                lock = read_selected_module_lock(args.module_lock, args.module_lock_sha256)
            elif args.module_lock is not None:
                lock = read(args.module_lock, MAX_LOCK_BYTES)
            options = {"dependencies": [read(path, MAX_SOURCE_BYTES) for path in args.dependency], "module_lock": lock}
            if args.command != "prepare-compilation-proof":
                options.update(proof_backend=selected_lean(args), proof_source=args.proof_source)
            if args.inputs:
                from .compiler_worker import requested as bounded_workers_requested

                raw_inputs = read(args.inputs, 16_384)
                supplied = json_document(raw_inputs)
                if type(supplied) is not dict:
                    raise LanguageError("INPUT_FIELDS", "input document must map declared names to values")
                options["inputs"] = {name: decode_value(value) for name, value in supplied.items()}

                module = parse(source)
                worker = (
                    not options["dependencies"]
                    and any(declaration.kind == "input" for declaration in module.declarations)
                    and bounded_workers_requested(export(module)["declarations"])
                )
                if worker or any(declaration.kind == "record" for declaration in module.declarations) or any(
                    declaration.kind == "record"
                    for raw in options["dependencies"] for declaration in parse(raw).declarations
                ):
                    options["input_request"] = raw_inputs
            if args.command == "prepare-compilation-proof":
                result = prepare_native(source, **options)
            elif args.command == "prove-compilation":
                result = certify_native(source, **options)
            else:
                from .certificates import decode_diagnostic_document

                artifact = decode_diagnostic_document(read(args.receipt))
                result = replay_native(source, artifact, **options)
            write_new(args.output, result)
            emit(result)
            return 0
        if args.command == "prove-physical-field":
            from .physical_polynomial_native import check_physical_field
            if args.output.exists() or args.output.is_symlink():
                raise LanguageError("OUTPUT_EXISTS", f"choose a new receipt path: {args.output}")
            if args.output.resolve() in (args.proof_source.resolve(), args.proof_source.with_suffix(".olean").resolve()):
                raise LanguageError("PROOF_OUTPUT_PATH", "Use distinct paths for the proof, object and JSON receipt")
            result = check_physical_field(
                source, read(args.request, 1536), read(args.candidate, 4096),
                installation=selected_lean(args), proof_path=args.proof_source,
            )
            write_new(args.output, result)
            emit(result)
            return 0
        if args.command in {"prove-moving-grid-transfer", "prove-joint-identification",
                            "prove-proxy-calibration", "prove-stratigraphic-posterior"}:
            if args.output.exists() or args.output.is_symlink():
                raise LanguageError("OUTPUT_EXISTS", f"choose a new receipt path: {args.output}")
            if args.output.resolve() in (args.proof_source.resolve(), args.proof_source.with_suffix(".olean").resolve()):
                raise LanguageError("PROOF_OUTPUT_PATH", "Use distinct paths for the proof, object and JSON receipt")
            if args.command in {"prove-joint-identification", "prove-proxy-calibration", "prove-stratigraphic-posterior"}:
                from .modules import MAX_SOURCE_BYTES
                extra = {"dependencies": [read(path, MAX_SOURCE_BYTES) for path in args.dependency]}
                if args.command == "prove-joint-identification":
                    decision = proof_decision(args)
                    if decision is not None:
                        extra["decision"] = decision
                if args.command == "prove-proxy-calibration":
                    if args.replay_receipt is None:
                        from .proxy_calibration_native import certify
                    else:
                        from .proxy_calibration_native import replay as certify
                        extra["receipt"] = read(args.replay_receipt)
                elif args.replay_receipt is not None:
                    from .joint_identification_replay import replay as certify
                    extra["receipt"] = read(args.replay_receipt)
                    if args.command == "prove-stratigraphic-posterior":
                        extra["stratigraphic_posterior"] = True
                elif args.command == "prove-stratigraphic-posterior":
                    from .stratigraphic_posterior_native import certify
                else:
                    from .joint_identification_native import certify
                request = read(args.request)
            else:
                from .moving_grid_native import GRID_LIMITS, certify_moving_grid_transfer as certify
                extra = {}
                request = read(args.request, GRID_LIMITS.bytes)
            result = certify(
                source, request, adopted_digest=args.request_digest, binding=args.binding,
                attachments=scientific_attachments(args.attachment), installation=selected_lean(args),
                proof_path=args.proof_source, **extra,
            )
            write_new(args.output, result)
            emit(result)
            return 0
        dependencies = [read(path, 1_000_000) for path in getattr(args, "dependency", [])]
        note_originals(source, dependencies)
        inputs = None
        if getattr(args, "inputs", None):
            raw_inputs = read(args.inputs)
            if ACTIVE.get() is not None:
                ACTIVE.get().add("input", raw_inputs, symbol="inputs", parents=("source",))
            supplied = json_document(raw_inputs)
            if not isinstance(supplied, dict):
                raise LanguageError("INPUT_FIELDS", "input document must map declared names to values")
            inputs = {name: decode_value(value) for name, value in supplied.items()}
        if args.command in _TRACE_COMMANDS:
            return _trace_command(args, source, dependencies, inputs)
        if args.command in {"answer-task", "assess-answers", "replay-answers"}:
            from . import answers
            from .modules import MAX_SOURCE_BYTES, source_digest
            options = dict(dependencies=dependencies, requests=scientific_requests(args.request))
            if args.command == "answer-task":
                if bool(args.native_reference) != (args.reference_environment is not None):
                    raise LanguageError("ANSWER_NATIVE_REFERENCE",
                                        "supply --native-reference and --reference-environment together")
                if len(set(args.native_reference)) != len(args.native_reference):
                    raise LanguageError("ANSWER_NATIVE_REFERENCE", "duplicate --native-reference binding")
                if args.native_reference:
                    options["native_reference"] = {
                        "rule": "original-input-reference/v1",
                        "environment": args.reference_environment,
                        "bindings": sorted(args.native_reference),
                    }
                slots = {}
                definitions = [(None, row) for row in args.category]
                definitions.extend(("exact_interval_set", row) for row in args.interval_set)
                definitions.extend(("exact_interval_union", row) for row in args.exact_interval_union)
                definitions.extend(("cover_outer_union", row) for row in args.outer_interval_union)
                definitions.extend(("absolute_tolerance", row) for row in args.point)
                definitions.extend(("maximum_width", row) for row in args.enclosure)
                for criterion, (slot, binding, operator, output, *bounds) in definitions:
                    if slot in slots:
                        raise LanguageError("ANSWER_TASK_SLOT", f"duplicate answer slot {slot}")
                    slots[slot] = {"binding": binding, "operator": operator, "output": output}
                    if criterion in ("exact_interval_set", "exact_interval_union", "cover_outer_union"):
                        slots[slot]["criterion"] = criterion
                    if criterion == "exact_interval_union":
                        slots[slot]["unit"] = bounds[0]
                    elif bounds:
                        width_field = "maximum_total_width" if criterion == "cover_outer_union" else criterion
                        slots[slot].update({"unit": bounds[0], width_field: bounds[1]})
                for member in ("world", "archive", "reading", "component"):
                    for selector in getattr(args, member):
                        slot, separator, selected = selector.partition("=")
                        if not separator:
                            raise LanguageError("ANSWER_TASK_SLOT", f"{member} selector requires SLOT={member.upper()}")
                        if slot not in slots:
                            raise LanguageError("ANSWER_TASK_SLOT", f"unknown answer slot {slot}")
                        if member in slots[slot]:
                            raise LanguageError("ANSWER_TASK_SLOT", f"duplicate {member} selector for slot {slot}")
                        slots[slot][member] = selected
                task = answers.prepare_answer_task(source, slots, **options, **package_options(args))
                digest = source_digest(task)
                task_format = answers.read_answer_task(task, digest)["format"]
                write_bytes_new(args.output, task)
                emit({"format": task_format, "task_sha256": digest})
                return 0
            task_path, task_digest = args.task
            task = read(task_path)
            adopted = answers.read_answer_task(task, task_digest)
            if adopted["format"] == answers.NATIVE_TASK:
                if args.proof_environment_digest != adopted["native_reference"]["environment"]:
                    raise LanguageError("ANSWER_NATIVE_ENVIRONMENT",
                                        "--proof-environment-digest must match the adopted reference environment")
                if args.lean is None:
                    raise LanguageError("ANSWER_NATIVE_INSTALLATION", "supply --lean for native reference verification")
                if args.lean_timeout is None:
                    args.lean_timeout = args.default_lean_timeout
                options["installation"] = selected_lean(args)
            elif any(value is not None for value in (
                args.lean, args.lean_dependencies, args.lean_timeout, args.proof_store,
                args.proof_environment_root, args.proof_environment_manifest, args.proof_environment_digest,
                args.owned_library, args.owned_library_digest,
            )):
                raise LanguageError("ANSWER_NATIVE_POLICY_REQUIRED",
                                    "Lean options require an answer task that adopts native references")
            options.update(task=task, task_digest=task_digest, attachments=scientific_attachments(args.attachment),
                           submission_format="source" if args.answer_source else "data",
                           submission=read(args.answer_source or args.answer_file),
                           submission_dependencies=[read(path, MAX_SOURCE_BYTES) for path in args.answer_dependency],
                           **package_options(args))
            if args.command == "replay-answers":
                result = answers.replay_answers(source, json_document(read(args.receipt)), **options)
            else:
                result = answers.assess_answers(source, **options)
            write_new(args.output, result)
            emit(result)
            return {"MATCH": 0, "MISMATCH": 1, "UNASSESSABLE": 3}[result["status"]]
        if args.command in {"workflow", "replay-workflow"}:
            from .api import run_workflow, replay_workflow

            lock = read_selected_module_lock(args.module_lock, args.module_lock_sha256)
            options = dict(dependencies=dependencies, inputs=inputs,
                           module_lock=lock, module_lock_sha256=args.module_lock_sha256,
                           request=read(args.certificate_request) if args.certificate_request else None,
                           requests=request_reader(args.request),
                           attachments=attachment_reader(args.attachment),
                           proof_backend=workflow_proof_backend(args),
                           host_selection=composed_host_selection(args))
            options.update(package_options(args))
            publication = (args.producer_readout, args.producer_readout_trust, args.producer_readout_max_age)
            if any(value is not None for value in (*publication, args.producer_readout_replacement)):
                from time import time
                from .producer_host import ProducerHost

                if (any(value is None for value in publication) or args.producer_registry is not None
                        or args.producer_original):
                    raise LanguageError("PRODUCER_READOUT_SELECTION",
                                        "Select the readout, current trust and its age without other producer inputs")
                path, pin = args.producer_readout
                trust_path, trust_pin = args.producer_readout_trust
                reopen = ProducerHost.from_readout if readout is None else readout
                options["producer_host"] = reopen(
                    path, pin, trust_raw=read(trust_path, 262_144), trust_sha256=trust_pin,
                    now=int(time()), max_age=args.producer_readout_max_age,
                    replacement=args.producer_readout_replacement,
                )
            elif args.producer_registry:
                from .producer_host import ProducerHost
                options["producer_host"] = ProducerHost(read(args.producer_registry), scientific_attachments(args.producer_original))
            elif args.producer_original:
                raise LanguageError("PRODUCER_HOST", "--producer-original requires an independent --producer-registry")
            if args.command == "workflow":
                result = run_workflow(source, binding=args.binding, **options)
            else:
                result = replay_workflow(source, json_document(read(args.receipt)), **options)
            note_result(result, "workflow")
            write_new(args.output, result)
            emit(result)
            return workflow_exit(result)
        if args.command == "parse":
            result = {"status": "PARSED", "syntax": export(parse(source)), "type_checking_established": False}
        elif args.command in {"check", "compile"}:
            expected_lock = read_selected_module_lock(args.module_lock, args.module_lock_sha256)
            if args.command == "check":
                from .studies.evidence_program import selected as staged_study
                if staged_study(parse(source)) is not None:
                    from .source_library import catalogue

                    view = catalogue(source, dependencies=dependencies, expected_lock=expected_lock)
                    emit({"status": "CHECKED_STAGED_SOURCE", "authority": view["authority"],
                          "lock": view["lock"], "modules": view["modules"], "study": view["evidence_study"]})
                    return 0
            artifact = (compile_source(source, dependencies) if expected_lock is None else
                        compile_source(source, dependencies, expected_lock=expected_lock))
            note_result(artifact, "compiler")
            if args.command == "compile":
                write_new(args.output, artifact, compact_if_needed=True)
            result = {"status": "CHECKED" if args.command == "check" else "COMPILED_TYPED_SOURCE",
                      "identity": artifact["identity"], "bindings": artifact["bindings"],
                      "inputs": artifact["inputs"], "authority": artifact["authority"]}
            if "questions" in artifact:
                if args.command == "check" and not args.json and expected_lock is None:
                    from .question_authoring import question_view
                    print(question_view(parse(source), artifact["questions"]))
                    return 0
                result["questions"] = artifact["questions"]
                if "investigation" in artifact:
                    result.update(investigation_identity=artifact["investigation"]["identity"],
                                  execution_established=False)
            if expected_lock is not None:
                result["front_end"] = {
                    "format": "scicert-language-checked-front-end/1",
                    "source_sha256": artifact["source_sha256"],
                    "original_lock_sha256": args.module_lock_sha256,
                    "resolved_lock_sha256": artifact["execution_plan"]["module_lock_sha256"],
                    "original_syntax": export(parse(source)),
                    "resolved_lock": artifact["lock"],
                }
        elif args.command == "validate-compilation":
            artifact = json_document(read(args.artifact))
            result = validate_compilation(source, artifact, dependencies)
            result = {"status": "HOST_SOURCE_CORRESPONDENCE_MATCH", "identity": result["identity"],
                      "verified_compilation_established": False}
        elif args.command in {"run", "run-compiled"}:
            limits = {key: getattr(args, key) for key in asdict(Limits())}
            meter = {}
            options = dict(dependencies=dependencies, inputs=inputs, binding=args.binding, limits=limits, _meter=meter)
            if args.command == "run-compiled":
                result = run_compiled(source, read(args.artifact), **options)
            else:
                result = run_source(source, **options)
            return _publish_execution(result, path=args.output, meter=meter)
        elif args.command == "replay":
            meter = {}
            result = replay_source(source, json_document(read(args.receipt)), dependencies=dependencies, inputs=inputs,
                                   _meter=meter)
            return _publish_execution(result, meter=meter)
        elif args.command in {"certify", "replay-certificate"}:
            from .certificates import certify, replay_certificate
            request = json_document(read(args.request))
            if args.command == "certify":
                options = dict(backend=args.backend, proof_backend=selected_lean(args), dependencies=dependencies)
                if args.artifact:
                    from .api import verify_compiled
                    result = verify_compiled(source, read(args.artifact), request=request, **options)
                else:
                    result = certify(source, request, **options)
                note_result(result, "certificate")
                write_new(args.output, result)
            elif args.command == "replay-certificate":
                result = replay_certificate(source, request, read(args.receipt), backend=args.backend,
                                            proof_backend=selected_lean(args), dependencies=dependencies)
        else:
            raise LanguageError("CLI_DISPATCH", "No certificate or execution route for this command")
        emit(result)
        if args.command in {"certify", "replay-certificate"}:
            # Exit3 means a retained, validly formed but unestablished certificate.
            return 0 if result["verification"].get("status") in {"ACCEPTED", "ESTABLISHED"} else 3
        return 0
    except VerificationError as error:
        emit({"status": "ERROR", "diagnostic": error.diagnostic()}, stream=sys.stderr)
        return 2
    except (LanguageError, OSError) as error:
        if isinstance(error, LanguageError):
            from .api import _language_diagnostic

            detail = _language_diagnostic(error, include_source=True)
            if hasattr(error, "guard"):
                detail["guard"] = error.guard
        else:
            detail = {"code": "IO_ERROR", "message": str(error)}
        report = {"status": "ERROR", "diagnostic": detail}
        if isinstance(error, LanguageError):
            from .registry import diagnostic_hint

            hint = diagnostic_hint(error.code, getattr(args, "command", None))
            if hint:
                report["discovery"] = hint
        if hasattr(error, "terminal"):
            report["terminal"] = error.terminal
            # The execution record has already been captured when possible.
            # Keep this path independent of the failed output destination.
            sys.stderr.write(json.dumps(report, sort_keys=True, allow_nan=False) + "\n")
        else:
            emit(report, stream=sys.stderr)
        return 2


if __name__ == "__main__":
    raise SystemExit(main())
