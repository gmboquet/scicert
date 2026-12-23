"""Compile the selected bounded manuscript in its pristine verifier workspace."""

from io import BytesIO
import os
from pathlib import Path
import sys
from time import monotonic

from ..core.budget import Budget, Limits
from ..core.codec import canonical, decode, raw_digest
from ..core.errors import VerificationError, require
from ..core.lean_audit import axiom_reports
from ..core.lean_bridge import (
    CHECKER_STACK_KIB, COMPILER_DIAGNOSTIC_BYTES, _compiler_process, compiler_resource_exhausted,
)
from ..core.proof_environment import ProofEnvironment, file_hash
from ..policy.trust_snapshot import read_trust_snapshot
from .formal_manuscript_staging import manuscript_kernel_workspace
from .geolean_handoff_common import LIMITS, MAX_ORIGINAL_BYTES, MAX_TOTAL_BYTES
from .published_originals import _open_original, validate_file_inventory, write_publication


CAPTURE = "scicert-formal-manuscript-compiler-capture/1"
EXECUTION = "scicert-formal-manuscript-compiler-invocation/1"
IMPORTS = "scicert-formal-manuscript-direct-imports/1"
AUDIT = "scicert-formal-manuscript-kernel-audit/1"
AUDIT_MANIFEST = "manuscript-kernel-audit.json"
_CODE = "FORMAL_MANUSCRIPT_COMPILER"
_MEMORY_MIB = 512


def _time_left(budget, reserve):
    seconds = budget.limits.seconds - (monotonic() - budget.started) - reserve
    require(seconds > 0, "TIME_LIMIT")
    return seconds


def _invoke(argv, *, workspace, runtime, budget, reserve, retain):
    timeout = _time_left(budget, reserve)
    result, usage, elapsed, termination = _compiler_process(
        argv, cwd=workspace.root, environment=runtime, timeout=timeout,
        diagnostic_limit=COMPILER_DIAGNOSTIC_BYTES, raw_output=True,
    )
    diagnostics = (result.stdout + result.stderr).decode("utf-8", errors="replace") if result.returncode else ""
    exhausted = termination is not None or compiler_resource_exhausted(diagnostics)
    manifest = workspace.manifest
    material = {
        "format": EXECUTION, "argv": argv, "compiler_sha256": manifest["environment"]["compiler_sha256"],
        "environment_sha256": manifest["environment"]["sha256"], "cwd": str(workspace.root),
        "process_environment": runtime, "returncode": result.returncode, "termination": termination,
        "resource_exhausted": exhausted, "timeout_nanoseconds": int(timeout * 1_000_000_000),
        "diagnostic_limit_bytes": COMPILER_DIAGNOSTIC_BYTES, "elapsed_nanoseconds": elapsed,
        "user_cpu_nanoseconds": round(usage.ru_utime * 1_000_000_000),
        "system_cpu_nanoseconds": round(usage.ru_stime * 1_000_000_000),
        "peak_memory_bytes": usage.ru_maxrss * (1 if sys.platform == "darwin" else 1024),
        "stdout": retain(result.stdout), "stderr": retain(result.stderr),
    }
    return result, material


def _direct_imports(observed, *, workspace, environment, inventory, declared, compiled, budget, blocked):
    """Bind the compiler's resolved direct imports to approved or freshly compiled objects."""
    try:
        paths = observed.decode("utf-8").splitlines()
    except UnicodeDecodeError as error:
        raise VerificationError(_CODE + "_IMPORT_OUTPUT") from error
    names = ("Init", *declared)
    require(len(paths) == len(names), _CODE + "_IMPORT_ROSTER")
    imports = []
    for name, reported in zip(names, paths, strict=True):
        require(bool(reported) and "\x00" not in reported, _CODE + "_IMPORT_OUTPUT")
        if name in compiled:
            root, location = workspace.root, name + ".olean"
            ref, component = compiled[name], "fresh-workspace"
        else:
            root = environment.root
            location = "toolchain/lib/lean/" + name.replace(".", "/") + ".olean"
            entry = inventory.get(location, {})
            require(entry.get("type") == "file", _CODE + "_IMPORT_SCOPE", name)
            ref, component = {"sha256": entry["sha256"], "bytes": entry["bytes"]}, "toolchain"
        expected = root / location
        actual = Path(reported)
        if not actual.is_absolute():
            actual = workspace.root / actual
        try:
            resolved = actual.resolve(strict=True)
        except (OSError, RuntimeError) as error:
            raise VerificationError(_CODE + "_IMPORT_SCOPE", path=name) from error
        require(resolved == expected and expected.is_file() and not expected.is_symlink()
                and expected.stat().st_size == ref["bytes"]
                and ref["sha256"] not in blocked, _CODE + "_IMPORT_SCOPE", name)
        require(file_hash(expected, tick=budget.tick) == ref["sha256"], _CODE + "_IMPORT_ORIGINAL", name)
        imports.append({"module": name, "component": component, "path": location, **ref})
    return {"format": IMPORTS, "direct_imports": imports}


def _take_output(workspace, filename):
    directory = os.open(workspace.root, os.O_RDONLY | os.O_DIRECTORY | os.O_NOFOLLOW | os.O_CLOEXEC)
    try:
        info = os.stat(filename, dir_fd=directory, follow_symlinks=False)
        require(0 < info.st_size <= MAX_ORIGINAL_BYTES and info.st_uid == os.getuid(), _CODE + "_OUTPUT")
        with _open_original(directory, filename, info, _CODE + "_OUTPUT") as stream:
            raw = stream.read(info.st_size + 1)
        require(len(raw) == info.st_size, _CODE + "_OUTPUT")
        return raw
    except (FileNotFoundError, NotADirectoryError) as error:
        raise VerificationError(_CODE + "_OUTPUT", "The compiler did not produce its selected object") from error
    finally:
        os.close(directory)


def _failed(invocation):
    return invocation["returncode"] != 0 or invocation["termination"] is not None


def _compile_originals(publication, *, publication_sha256, selection, adopted_digest, plan_sha256,
                       trust_raw, trust_sha256, original, now, max_age, environment, seconds=240):
    """Return the distinct raw compiler originals and a capture awaiting declaration audit."""
    require(type(environment) is ProofEnvironment and type(seconds) is int and 1 < seconds <= 3600,
            _CODE + "_HOST")
    contents, attempts = {}, []
    budget = Budget(Limits(seconds=seconds))
    status = "COMPILER_CAPTURED_AWAITING_AUDIT"
    with manuscript_kernel_workspace(
        publication, publication_sha256=publication_sha256, selection=selection, adopted_digest=adopted_digest,
        plan_sha256=plan_sha256, trust_raw=trust_raw, trust_sha256=trust_sha256, original=original,
        now=now, max_age=max_age,
    ) as workspace:
        manifest = workspace.manifest
        expected = manifest["environment"]
        environment_data = environment.manifest
        inventory = environment_data["inventory"]
        compiler = environment.root / expected["compiler_relative_path"]
        require(environment.identity == expected["sha256"]
                and environment_data["compiler"]["relative_path"] == expected["compiler_relative_path"]
                and inventory[expected["compiler_relative_path"]]["sha256"] == expected["compiler_sha256"],
                _CODE + "_ENVIRONMENT")
        trust = read_trust_snapshot(BytesIO(trust_raw), error_code=_CODE + "_TRUST")
        blocked = trust.withdrawn | trust.advisories
        require(all(entry.get("sha256") not in blocked for entry in inventory.values()), _CODE + "_RESTRICTED")

        def retain(raw):
            pin = raw_digest(raw)
            require(pin not in blocked, _CODE + "_RESTRICTED")
            contents[pin] = raw
            return {"sha256": pin, "bytes": len(raw)}

        runtime = {"PATH": str(compiler.parent), "LC_ALL": "C",
                   "LEAN_SYSROOT": str(environment.root / expected["sysroot_relative_path"]),
                   "LEAN_PATH": str(workspace.root)}
        prefix = [str(compiler), "-j", "1", f"--tstack={CHECKER_STACK_KIB}", "-M", str(_MEMORY_MIB)]
        compiled = {}
        before_inventory = monotonic()
        environment.verify(tick=budget.tick)
        # Preserve a bounded final inventory check even when a child times out.
        reserve = max(0.25, monotonic() - before_inventory + 0.25)
        for invoke in manifest["invocations"]:
            module = invoke["module"]
            source = manifest["modules"][module]
            workspace.require_inputs(compiled)
            source_ref = retain((workspace.root / (module + ".lean")).read_bytes())
            require(source_ref == source["source"], _CODE + "_SOURCE")
            row = {"module": module, "source": source_ref, "output_roles": invoke["output_roles"],
                   "imports": None, "object": None, "compilation": None}
            probe, measurement = _invoke(
                [*prefix, "--deps", module + ".lean"], workspace=workspace, runtime=runtime,
                budget=budget, reserve=reserve, retain=retain,
            )
            row["dependency_probe"] = retain(canonical({**measurement, "source": source_ref}, LIMITS))
            attempts.append(row)
            workspace.require_inputs(compiled)
            if _failed(measurement):
                status = "COMPILER_RESOURCE_LIMIT" if measurement["resource_exhausted"] else "DEPENDENCY_DISCOVERY_REJECTED"
                break
            imports = _direct_imports(
                probe.stdout, workspace=workspace, environment=environment, inventory=inventory,
                declared=source["imports"], compiled=compiled, budget=budget, blocked=blocked,
            )
            row["imports"] = retain(canonical(imports, LIMITS))
            _, measured = _invoke(
                [*prefix, *invoke["arguments"]], workspace=workspace, runtime=runtime, budget=budget,
                reserve=reserve, retain=retain,
            )
            if not _failed(measured):
                raw = _take_output(workspace, invoke["output_roles"]["object"])
                pin = raw_digest(raw)
                require(pin not in {item["sha256"] for item in compiled.values()}
                        and pin not in manifest["files"], _CODE + "_OUTPUT_ALIAS")
                compiled[module] = row["object"] = retain(raw)
                workspace.require_inputs(compiled)
            row["compilation"] = retain(canonical({**measured, "source": source_ref, "object": row["object"]}, LIMITS))
            if _failed(measured):
                status = "COMPILER_RESOURCE_LIMIT" if measured["resource_exhausted"] else "COMPILATION_REJECTED"
                break
        environment.verify(tick=budget.tick)
        if status == "COMPILER_CAPTURED_AWAITING_AUDIT":
            workspace.require_inputs(compiled)
    capture = {
        "format": CAPTURE, "status": status, "selection_sha256": adopted_digest, "publication_sha256": publication_sha256,
        "plan_sha256": plan_sha256, "approved_kernel_sha256": manifest["approved_kernel_sha256"],
        "current_trust_sha256": trust_sha256, "proof_environment_sha256": environment.identity,
        "compiler_sha256": expected["compiler_sha256"], "candidate": manifest["candidate"],
        "session_seconds": seconds, "compiler_memory_limit_mib": _MEMORY_MIB,
        "attempts": attempts, "required_named_axiom_audits": manifest["named_axiom_audits"],
        "kernel_checked": False, "independent_native_comparison_established": False,
        "scientific_use_authorized": False,
    }
    return capture, contents, manifest, workspace.plan_bytes, blocked


def compile_manuscript_originals(publication, **selection):
    """Capture the selected compiler invocations without granting a kernel verdict."""
    capture, originals, *_ = _compile_originals(publication, **selection)
    return capture, originals


def _named_audits(stdout, stderr, names, allowed_axioms):
    code = _CODE + "_NAMED_AXIOMS"
    try:
        streams = [raw.decode("utf-8") for raw in (stdout, stderr)]
    except UnicodeDecodeError as error:
        raise VerificationError(code) from error
    report_count = sum(
        "depends on axioms:" in line or "does not depend on any axioms" in line
        for stream in streams for line in stream.splitlines()
    )
    require(report_count == len(names), code)
    allowed = set(allowed_axioms)
    audits = {}
    for name in names:
        reports = [report for stream in streams for report in axiom_reports(stream, name)]
        require(len(reports) == 1 and reports[0] <= allowed, code, name)
        audits[name] = sorted(reports[0])
    return audits


def audit_manuscript_originals(publication, **selection):
    """Bind named audits to a fresh completed compilation of the approved originals."""
    capture, originals, manifest, plan_raw, blocked = _compile_originals(publication, **selection)
    capture_raw = canonical(capture, LIMITS)
    capture_pin = raw_digest(capture_raw)
    require(capture_pin not in blocked, _CODE + "_RESTRICTED")
    originals[capture_pin] = capture_raw
    result = {
        "format": AUDIT, "status": "MANUSCRIPT_COMPILATION_UNESTABLISHED",
        **{key: capture[key] for key in ("selection_sha256", "publication_sha256", "plan_sha256",
                                        "approved_kernel_sha256", "current_trust_sha256",
                                        "proof_environment_sha256", "compiler_sha256", "candidate")},
        "capture": {"sha256": capture_pin, "bytes": len(capture_raw)}, "capture_status": capture["status"],
        "kernel_checked": False, "independent_native_comparison_established": False,
        "empirical_validation_established": False, "scientific_use_authorized": False,
        "unresolved_claims": manifest["unresolved_claims"],
    }
    if capture["status"] != "COMPILER_CAPTURED_AWAITING_AUDIT":
        return result, originals

    final = capture["attempts"][-1]
    invocation = decode(originals[final["compilation"]["sha256"]], LIMITS)
    imports = decode(originals[final["imports"]["sha256"]], LIMITS)
    stdout = originals[invocation["stdout"]["sha256"]]
    stderr = originals[invocation["stderr"]["sha256"]]
    audits = _named_audits(stdout, stderr, manifest["named_axiom_audits"], manifest["allowed_axioms"])
    plan = decode(plan_raw, LIMITS)
    originals[capture["plan_sha256"]] = plan_raw
    targets = {"challenge": plan["challenge"], **{"claim:" + role: target for role, target in plan["claims"].items()}}
    exact_types = [
        {**row, **{key: targets[row["role"]][key] for key in (
            "expected_type", "candidate_declaration", "comparison_declaration",
        )}}
        for row in manifest["exact_type_declarations"]
    ]
    result.update(
        status="MANUSCRIPT_EXACT_TYPES_AND_AXIOMS_CHECKED", kernel_checked=True,
        independent_native_comparison_established=True, exact_type_declarations=exact_types, named_axiom_audits=audits,
        audited_invocation={**{key: final[key] for key in ("module", "source", "object", "imports", "compilation")},
                            **{key: invocation[key] for key in ("stdout", "stderr")},
                            "direct_imports": imports["direct_imports"]},
        original_sources={role: plan[key] for role, key in (
            ("definitions", "definition_sources"), ("submission", "candidate_source"),
            ("independent_comparison", "independent_comparison_source"),
        )},
    )
    return result, originals


def publish_manuscript_audit(publication, *, output, **selection):
    """Publish the selected audit and its fresh original closure with the manifest last."""
    output = Path(output)
    require(not output.exists() and not output.is_symlink(), _CODE + "_OUTPUT_EXISTS")
    report, originals = audit_manuscript_originals(publication, **selection)
    files = {pin: {"path": "objects/" + pin.removeprefix("sha256:"), "sha256": pin, "bytes": len(raw)}
             for pin, raw in sorted(originals.items())}
    validate_file_inventory(files, max_files=48, max_file_bytes=MAX_ORIGINAL_BYTES, total_limit=MAX_TOTAL_BYTES,
                            diagnostic_prefix=_CODE, allow_empty=True)
    report = {**report, "files": files}
    encoded = canonical(report, LIMITS)
    trust = read_trust_snapshot(BytesIO(selection["trust_raw"]), error_code=_CODE + "_TRUST")
    require(raw_digest(encoded) not in trust.withdrawn | trust.advisories, _CODE + "_RESTRICTED")
    write_publication(output, AUDIT_MANIFEST, encoded, originals, files)
    return report
