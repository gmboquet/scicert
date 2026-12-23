"""Observe a bounded installed certificate run on one selected DF03 publication."""

from time import monotonic_ns

from scicert.core.budget import Budget, Limits
from scicert.core.codec import canonical, decode, raw_digest
from scicert.core.errors import VerificationError, require
from scicert.core.identity import build_identity, registry_identity
from scicert.evidence.geolean_handoff_common import fields
from scicert.evidence.workload_measurement import _digest

from .ast import LanguageError
from .df01_publication import certify_preparation, reopen_preparation


POLICY = "scicert-df06-author-publication-runtime-policy/1"
OBSERVATION = "scicert-df06-author-publication-runtime-observation/1"
CODE = "DF06_AUTHOR_PUBLICATION_RUNTIME"
POLICY_LIMITS = Limits(bytes=16_384, depth=12, nodes=160)
_LIMIT_FIELDS = ("wall_seconds", "compiler_seconds", "compiler_cpu_ns", "compiler_peak_rss_bytes")


def read_runtime_policy(raw, approved):
    require(type(raw) is bytes and _digest(approved) and raw_digest(raw) == approved, CODE + "_POLICY_PIN")
    selected = fields(decode(raw, POLICY_LIMITS), ("format", "candidate", "publication_sha256",
                      "retained_certificate_sha256", "proof_environment_sha256", "compiler_sha256", "limits"),
                      CODE + "_POLICY")
    require(selected["format"] == POLICY and selected["candidate"] == {
        "checker_build": build_identity(), "registry_digest": registry_identity(),
    }, CODE + "_CANDIDATE")
    require(all(_digest(selected[key]) for key in ("publication_sha256", "proof_environment_sha256", "compiler_sha256"))
            and (selected["retained_certificate_sha256"] is None or _digest(selected["retained_certificate_sha256"])),
            CODE + "_ORIGINALS")
    limits = fields(selected["limits"], _LIMIT_FIELDS, CODE + "_LIMITS")
    require(all(type(value) is int and 0 < value < 2**63 for value in limits.values())
            and limits["compiler_seconds"] <= limits["wall_seconds"] <= 3600, CODE + "_LIMITS")
    return selected


def bind_certificate_measurements(certificate, measurements, policy):
    """Bind exact successful command rows to the fresh proof and its owned library."""
    proof = certificate["certificate"]["verification"]
    methods, inputs = [], []
    for index, row in enumerate(measurements, 1):
        body = {key: value for key, value in row.items() if key != "execution_sha256"}
        require(row["execution_sha256"] == raw_digest(canonical(body)) and row["sequence"] == index
                and row["compiler_sha256"] == policy["compiler_sha256"]
                and row["environment_sha256"] == policy["proof_environment_sha256"]
                and 0 < row["timeout_nanoseconds"] <= policy["limits"]["compiler_seconds"] * 1_000_000_000
                and row["returncode"] == 0 and row["timed_out"] is False, CODE + "_COMMAND")
        require(row["kind"] in {"method", "input"} and not inputs, CODE + "_COMMAND_ORDER")
        (methods if row["kind"] == "method" else inputs).append(row)
    require([row["execution_sha256"] for row in methods] == proof["owned_library"]["compiler_execution_sha256s"]
            and len(inputs) == 1, CODE + "_COMMAND_ROSTER")
    run, = inputs
    require(run["execution_sha256"] == proof["compiler_execution_sha256"]
            and run["source_sha256"] == proof["proof_source_sha256"]
            and run["object_sha256"] == proof["proof_object_sha256"]
            and proof["checker_build"] == policy["candidate"]["checker_build"]
            and proof["registry"] == policy["candidate"]["registry_digest"], CODE + "_PROOF")
    return [row["execution_sha256"] for row in measurements]


def observe_publication(publication, policy, *, retained, installation, proof_source):
    """Reopen and certify one author publication while retaining terminal measurements."""
    limits = policy["limits"]
    budget = Budget(Limits(seconds=limits["wall_seconds"]))
    start = monotonic_ns()
    phase = "PREPARATION"
    selected, result, roots, diagnostic = None, None, [], None
    try:
        arguments, options = reopen_preparation(publication, publication_sha256=policy["publication_sha256"])
        budget.tick()
        phase = "INSTALLATION"
        selected = installation()
        require(selected is not None and selected.compiler_measurements == []
                and selected.compiler_digest == policy["compiler_sha256"]
                and selected.proof_environment.identity == policy["proof_environment_sha256"]
                and selected.timeout == limits["compiler_seconds"], CODE + "_INSTALLATION")
        budget.tick()
        phase = "CERTIFICATE"
        result = certify_preparation(arguments, options, publication_sha256=policy["publication_sha256"],
                                     installation=selected, proof_source=proof_source, retained=retained, budget=budget)
        phase = "MEASUREMENT_BINDING"
        roots = bind_certificate_measurements(result, selected.compiler_measurements, policy)
        budget.tick()
    except (LanguageError, VerificationError, OSError) as error:
        diagnostic = getattr(error, "code", CODE + "_FILE")
    elapsed = monotonic_ns() - start
    rows = list(selected.compiler_measurements or ()) if selected is not None else []
    counters = {
        "wall_ns": elapsed,
        "compiler_cpu_ns": sum(row["user_cpu_nanoseconds"] + row["system_cpu_nanoseconds"] for row in rows),
        "compiler_peak_rss_bytes": max((row["peak_memory_bytes"] for row in rows), default=0),
    }
    exceeded = [key for key, value in counters.items() if value > (
        limits["wall_seconds"] * 1_000_000_000 if key == "wall_ns" else limits[key]
    )]
    if exceeded or diagnostic in {"TIME_LIMIT", "RESOURCE_LIMIT", "ARITHMETIC_LIMIT"}:
        status = "RESOURCE_LIMIT"
    elif diagnostic is not None:
        status = "FAILED"
    else:
        status = "SCOPED_CERTIFICATE_MEASURED"
        phase = "TERMINAL"
    evidence = result["certificate"]["evidence"] if result is not None else None
    return {
        "format": OBSERVATION, "status": status, "phase": phase, "diagnostic": diagnostic,
        "candidate": policy["candidate"], "publication_sha256": policy["publication_sha256"],
        "retained_certificate_sha256": policy["retained_certificate_sha256"],
        "compiler_sha256": policy["compiler_sha256"], "proof_environment_sha256": policy["proof_environment_sha256"],
        "limits": limits, "measurements": counters, "limits_exceeded": exceeded,
        "compiler_execution_sha256s": [row["execution_sha256"] for row in rows],
        "certificate_bound_execution_sha256s": roots,
        "source_to_certificate": evidence,
        "independent_host_reference_established": False, "physical_qualification_established": False,
        "scope": "Wall time covers local publication reopen, backend setup and certification. CPU and RSS cover the measured Lean method and input processes only.",
    }, result, rows
