"""Host measurements for an externally adopted producer/verifier execution schedule.

Only host-installed Python adapters execute. The input protocol contains IDs and
digests, never executable instructions. Workers here are for trusted host jobs,
not a sandbox. A report is local measurement evidence; validation recomputes the
inventory, constraints and summaries but does not reproduce elapsed time.
"""
import ast
from collections import Counter
from dataclasses import dataclass
from fractions import Fraction
import inspect
import multiprocessing
import os
from pathlib import Path
import platform
import re
import time

from scicert.core.budget import Limits
from scicert.core.codec import canonical, decode, raw_digest
from scicert.core.errors import VerificationError, require
from scicert.core.worker_measurement import (
    close_worker, exact_percentile, isolate_worker, process_rss_high_water_bytes,
    worker_group, worker_measurements,
)
from scicert.numerics.rational import format_q


PROTOCOL = "scicert-host-job-performance-protocol/1"
REPORT = "scicert-host-job-performance-report/1"
TERMINAL = {"COMPLETED", "REJECTED", "UNSUPPORTED", "FAILED", "RESOURCE_LIMIT"}
OTHER = {"TIMED_OUT", "NOT_STARTED", "STARTUP_TIMEOUT", "STARTUP_FAILED", "WORKER_LOST"}
MEASUREMENTS = {"wall_time_ns", "cpu_time_ns", "peak_memory_bytes", "worker_rss_high_water_bytes"}
TARGETS = {"minimum_supported", "minimum_useful", "maximum_p95_attempt_ns", "maximum_attempt_peak_python_bytes"}
HOST_OUTPUT_DIRECTORY = "SCICERT_HOST_JOB_OUTPUT_DIRECTORY"
HASH = re.compile(r"sha256:[0-9a-f]{64}")
ID = re.compile(r"[A-Za-z0-9][A-Za-z0-9_.:/-]{0,127}")
_BOUND_ENVIRONMENT_LIMITS = Limits(bytes=256 * 1024, depth=16, nodes=16_384)
_BOUND_ORIGINALS_LIMIT = 64
_BOUND_ORIGINAL_BYTES = Limits().bytes


def bound_original_limit(environment):
    """The general host has one fixed bound for every declared environment."""
    return _BOUND_ORIGINALS_LIMIT


SCOPE = {
    "execution": "host-owned-spawn/workers",
    "cold": "first invocation in a newly spawned worker; OS caches uncontrolled",
    "warm": "subsequent invocation in the same worker and same case",
    "latency": "parent monotonic dispatch to response; startup reported separately",
    "usefulness": "exact reference-output digest and completed status",
    "memory": "Python allocation peak per attempt; RSS is single worker lifetime high-water, excludes descendants",
    "resource_enforcement": "parent startup/attempt deadlines; memory ceiling assessed after measurement",
    "production_capacity_established": False,
}


def _fields(value, fields, code):
    require(type(value) is dict and set(value) == fields, code)


def _hash(value):
    return raw_digest(canonical(value))


def _id(value):
    return type(value) is str and ID.fullmatch(value) is not None


def _digest(value):
    return type(value) is str and HASH.fullmatch(value) is not None


def _count(value):
    return type(value) is int and value >= 0


def _protocol(raw, pin):
    require(type(raw) is bytes and _digest(pin) and raw_digest(raw) == pin, "PERFORMANCE_PROTOCOL_PIN")
    p = decode(raw)
    _fields(p, {"format", "task", "startup_timeout_ns", "attempt_timeout_ns", "cases", "targets"},
            "PERFORMANCE_PROTOCOL_FIELDS")
    require(p["format"] == PROTOCOL and _id(p["task"]), "PERFORMANCE_TASK")
    for name in ("startup_timeout_ns", "attempt_timeout_ns"):
        require(_count(p[name]) and 0 < p[name] <= (2**63 - 1) // 4096, "PERFORMANCE_DEADLINE")
    require(type(p["cases"]) is list and p["cases"], "PERFORMANCE_CASES")
    names, size = set(), 0
    for c in p["cases"]:
        _fields(c, {"id","role","job","implementation","input","reference","sessions","warm_repetitions"},
                "PERFORMANCE_CASE_FIELDS")
        require(_id(c["id"]) and c["id"] not in names and _id(c["job"])
                and c["role"] in ("producer","verifier") and all(_digest(c[k]) for k in ("implementation","input","reference")),
                "PERFORMANCE_CASE")
        require(_count(c["sessions"]) and c["sessions"] > 0 and _count(c["warm_repetitions"]),
                "PERFORMANCE_REPETITIONS")
        names.add(c["id"])
        size += c["sessions"]*(1+c["warm_repetitions"])
    require(size <= 4096, "PERFORMANCE_INVENTORY_LIMIT")
    _fields(p["targets"], TARGETS, "PERFORMANCE_TARGET_FIELDS")
    require(all(_count(v) for v in p["targets"].values())
            and max(p["targets"]["minimum_supported"],p["targets"]["minimum_useful"]) <= size,
            "PERFORMANCE_TARGET")
    return p


@dataclass(frozen=True)
class BoundHostContext:
    """Exact supplemental originals committed by a host job's environment."""

    environment_raw: bytes
    originals: tuple[bytes, ...]

    def _validate(self, environment_digest):
        code = "PERFORMANCE_HOST_JOB_CONTEXT"
        require(type(self.environment_raw) is bytes and 0 < len(self.environment_raw) <= _BOUND_ENVIRONMENT_LIMITS.bytes
                and type(self.originals) is tuple and 0 < len(self.originals) <= _BOUND_ORIGINALS_LIMIT
                and all(type(raw) is bytes and raw for raw in self.originals)
                and sum(map(len, self.originals)) <= _BOUND_ORIGINAL_BYTES, code)
        require(raw_digest(self.environment_raw) == environment_digest, code)
        environment = decode(self.environment_raw, _BOUND_ENVIRONMENT_LIMITS)
        require(len(self.originals) <= bound_original_limit(environment), code)
        pins = [raw_digest(raw) for raw in self.originals]
        require(type(environment) is dict and environment.get("bound_original_sha256s") == pins
                and len({environment_digest, *pins}) == len(pins) + 1, code)


@dataclass(frozen=True)
class HostJob:
    """A top-level, importable host function returning status and result bytes.

    The identity commits to function selection, defining source file, and a
    host-selected environment/dependency closure digest. The host is responsible
    for installing and attesting the environment corresponding to that digest.
    The function receives the measured input bytes and, when configured, the
    context originals committed by that environment as a second argument.
    A job can receive a fresh host-owned output directory via HOST_OUTPUT_DIRECTORY.
    A same-worker schedule gives every invocation its own directory.
    An optional immutable launch context is independently selected by the host
    and recorded in the measured report, separate from the job identity.
    """
    run: object
    environment_digest: str
    context: BoundHostContext | None = None
    output_directory: Path | None = None
    attempt_output_directories: tuple[Path, ...] = ()
    launch_context: bytes | None = None

    def identity(self):
        require(inspect.isfunction(self.run) and self.run.__qualname__ == self.run.__name__
                and self.run.__name__ != "<lambda>" and _digest(self.environment_digest), "PERFORMANCE_HOST_JOB")
        if self.context is not None:
            require(type(self.context) is BoundHostContext, "PERFORMANCE_HOST_JOB_CONTEXT")
            self.context._validate(self.environment_digest)
        if self.launch_context is not None:
            require(self.context is None and type(self.launch_context) is bytes
                    and 0 < len(self.launch_context) <= _BOUND_ENVIRONMENT_LIMITS.bytes,
                    "PERFORMANCE_HOST_LAUNCH_CONTEXT")
        path = inspect.getsourcefile(self.run)
        require(path is not None, "PERFORMANCE_HOST_JOB")
        return _job_identity(self.run.__module__ + "." + self.run.__qualname__,
                             Path(path).read_bytes(), self.environment_digest)


def _job_identity(entry, source, environment):
    return _hash({"entry": entry, "source": raw_digest(source), "environment": environment})


@dataclass(frozen=True)
class RetainedHostJob:
    """Original source preimage for an archived timing report's job identity."""
    entry: str
    source: bytes
    environment_digest: str

    def identity(self):
        require(type(self.entry) is str and re.fullmatch(r"(?:[A-Za-z_]\w*\.)+[A-Za-z_]\w*", self.entry, re.ASCII)
                and type(self.source) is bytes and _digest(self.environment_digest), "PERFORMANCE_HOST_JOB")
        try:
            program = ast.parse(self.source)
        except (SyntaxError, ValueError, RecursionError) as error:
            raise VerificationError("PERFORMANCE_HOST_JOB") from error
        name = self.entry.rsplit(".", 1)[1]
        require(any(isinstance(node, ast.FunctionDef) and node.name == name for node in program.body),
                "PERFORMANCE_HOST_JOB")
        return _job_identity(self.entry, self.source, self.environment_digest)


def _configure_output_directory(directory):
    require(directory.resolve(strict=True) == directory and directory.is_dir() and not any(directory.iterdir()),
            "PERFORMANCE_HOST_OUTPUT_DIRECTORY")
    os.environ[HOST_OUTPUT_DIRECTORY] = os.fspath(directory)


def _worker(conn, job, implementation, raw, original_limit):
    try:
        isolate_worker()
        require(job.identity() == implementation, "PERFORMANCE_HOST_JOB_CHANGED")
        if job.output_directory is not None:
            _configure_output_directory(job.output_directory)
        directories = iter(job.attempt_output_directories)
        context = job.context if job.launch_context is None else job.launch_context
        arguments = (raw,) if context is None else (raw, context)
        conn.send("READY")
        while conn.recv() == "RUN":
            original = None
            with worker_measurements() as measurements:
                try:
                    if job.attempt_output_directories:
                        _configure_output_directory(next(directories))
                    status, result = job.run(*arguments)
                    require(status in TERMINAL and type(result) is bytes, "PERFORMANCE_JOB_OUTPUT")
                    proof = raw_digest(result)
                    diagnostic = None
                    if original_limit is not None and status == "COMPLETED":
                        if len(result) <= original_limit:
                            original = result
                        else:
                            status, diagnostic = "RESOURCE_LIMIT", "PERFORMANCE_ORIGINAL_OUTPUT_LIMIT"
                except VerificationError as exc:
                    status, proof, diagnostic = "FAILED", None, exc.code
                except Exception as exc:
                    status, proof, diagnostic = "FAILED", None, type(exc).__name__
            measurements["worker_rss_high_water_bytes"] = process_rss_high_water_bytes()
            conn.send((status, proof, diagnostic, measurements, original))
    finally:
        conn.close()


def _inventory(case):
    for session in range(case["sessions"]):
        for iteration in range(1 + case["warm_repetitions"]):
            yield {"case":case["id"],"role":case["role"],"session":session,"iteration":iteration,
                   "phase":"cold" if iteration == 0 else "warm"}


def _row(spec):
    return {**spec,"status":"NOT_STARTED","result_digest":None,"diagnostic":None,"parent_ns":None,
            "latency_lower_ns":0,"latency_upper_ns":None, **dict.fromkeys(MEASUREMENTS)}


def _reply(conn, start, budget):
    remaining = budget - (time.monotonic_ns() - start)
    while remaining > 0:
        if conn.poll(min(remaining, 30_000_000_000) / 1_000_000_000):
            break
        remaining = budget - (time.monotonic_ns() - start)
    else:
        return None
    msg = conn.recv()
    elapsed = time.monotonic_ns()-start
    return (elapsed,msg) if elapsed <= budget else None


@dataclass
class _CompletedOriginals:
    output_limit: int
    remaining: int
    files: dict
    on_completed_attempt: object = None

    def record(self, pin, raw):
        require(type(raw) is bytes and len(raw) <= self.output_limit and raw_digest(raw) == pin,
                "PERFORMANCE_ORIGINAL_OUTPUT")
        if pin not in self.files:
            require(len(raw) <= self.remaining, "PERFORMANCE_ORIGINAL_INVENTORY_LIMIT")
            self.files[pin] = raw
            self.remaining -= len(raw)


def _run_session(rows, case, raw, job, protocol, originals):
    # One fresh worker per session; every warm row shares the same process and
    # the same case/input. A dead worker cannot silently become a warm sample.
    startup = {"case":case["id"], "session":rows[0]["session"], "status":"UNSUPPORTED", "elapsed_ns":None}
    if job is None:
        for row in rows:
            row.update(status="UNSUPPORTED",diagnostic="HOST_JOB_UNAVAILABLE")
        return startup
    require(type(job) is HostJob and job.identity() == case["implementation"], "PERFORMANCE_HOST_JOB_CHANGED")
    ctx=multiprocessing.get_context("spawn")
    parent, child = ctx.Pipe()
    output_limit = originals.output_limit if originals is not None else None
    process = ctx.Process(target=_worker, args=(child,job,case["implementation"],raw,output_limit))
    started = time.monotonic_ns()
    group = None
    try:
        process.start()
        child.close()
        ready = _reply(parent,started,protocol["startup_timeout_ns"])
        if ready is None:
            startup.update(status="STARTUP_TIMEOUT",elapsed_ns=time.monotonic_ns()-started)
            rows[0].update(status="STARTUP_TIMEOUT",diagnostic="WORKER_NOT_READY")
            return startup
        require(ready[1] == "READY", "PERFORMANCE_STARTUP_MESSAGE")
        group = worker_group(process)
        startup.update(status="READY",elapsed_ns=ready[0])
        for row in rows:
            now = time.monotonic_ns()
            parent.send("RUN")
            response = _reply(parent,now,protocol["attempt_timeout_ns"])
            if response is None:
                row.update(status="TIMED_OUT",diagnostic="HOST_ATTEMPT_DEADLINE",
                           parent_ns=time.monotonic_ns()-now,latency_lower_ns=protocol["attempt_timeout_ns"])
                break
            elapsed,(status,proof,diagnostic,measurements,original) = response
            row.update(status=status,result_digest=proof,diagnostic=diagnostic,parent_ns=elapsed,
                       latency_lower_ns=elapsed,latency_upper_ns=elapsed,**measurements)
            if originals is not None and status == "COMPLETED":
                originals.record(proof, original)
                if originals.on_completed_attempt is not None:
                    originals.on_completed_attempt(row.copy(), original)
        else:
            parent.send("STOP")
    except (EOFError, OSError, ValueError, TypeError, RuntimeError) as exc:
        if startup["status"] != "READY":
            startup.update(status="STARTUP_FAILED",elapsed_ns=time.monotonic_ns()-started)
            rows[0].update(status="STARTUP_FAILED",diagnostic=type(exc).__name__)
        else:
            unfinished = next((r for r in rows if r["status"] == "NOT_STARTED"), None)
            if unfinished is not None:
                unfinished.update(status="WORKER_LOST",diagnostic=type(exc).__name__,parent_ns=time.monotonic_ns()-now)
    finally:
        child.close()
        close_worker(process, parent, terminate=any(r["status"] in OTHER for r in rows), group=group)
    return startup


def _bounds(rows, low, high, q):
    lower = exact_percentile([r[low] for r in rows],q)
    finite = sorted(r[high] for r in rows if r[high] is not None)
    position = (len(rows)-1)*q
    upper_index = -(-position.numerator // position.denominator)
    upper = None
    if upper_index < len(finite):
        lo = position.numerator//position.denominator
        upper = format_q(finite[lo]+(finite[upper_index]-finite[lo])*(position-lo))
    return {"lower":format_q(lower),"upper":upper}


def _summary(rows, cases):
    supported = sum(row["status"] in {"COMPLETED", "REJECTED"} for row in rows)
    useful = sum(row["status"] == "COMPLETED" and row["result_digest"] == cases[row["case"]]["reference"]
                 for row in rows)
    peaks = [row["peak_memory_bytes"] for row in rows if row["peak_memory_bytes"] is not None]
    rss = [row["worker_rss_high_water_bytes"] for row in rows if row["worker_rss_high_water_bytes"] is not None]
    return {
        "planned": len(rows),
        "status_counts": dict(sorted(Counter(row["status"] for row in rows).items())),
        "supported": supported,
        "useful": useful,
        "supported_fraction": format_q(Fraction(supported, len(rows))),
        "useful_fraction": format_q(Fraction(useful, len(rows))),
        "sum_observed_parent_ns": sum(row["parent_ns"] or 0 for row in rows),
        "worker_cpu_ns_lower": sum(row["cpu_time_ns"] or 0 for row in rows),
        "p50_attempt_ns": _bounds(rows, "latency_lower_ns", "latency_upper_ns", Fraction(1, 2)),
        "p95_attempt_ns": _bounds(rows, "latency_lower_ns", "latency_upper_ns", Fraction(19, 20)),
        "peak_python_bytes_observed": max(peaks, default=None),
        "memory_observed_count": len(peaks),
        "max_single_worker_rss_high_water_bytes": max(rss, default=None),
    }


def _maximum_status(lower, upper, ceiling):
    if lower is not None and lower > ceiling:
        return "MISSED"
    if upper is not None and upper <= ceiling:
        return "MET"
    return "UNRESOLVED"


def _derive(plan, rows, startups):
    cases = {case["id"]: case for case in plan["cases"]}
    aggregate = _summary(rows, cases)
    groups = {}
    for dimension in ("case", "role", "phase"):
        by_value = {}
        for row in rows:
            by_value.setdefault(row[dimension], []).append(row)
        groups[dimension] = {key: _summary(group, cases) for key, group in by_value.items()}

    targets = plan["targets"]
    p95 = aggregate["p95_attempt_ns"]
    peak = aggregate["peak_python_bytes_observed"]
    statuses = {
        "minimum_supported": "MET" if aggregate["supported"] >= targets["minimum_supported"] else "MISSED",
        "minimum_useful": "MET" if aggregate["useful"] >= targets["minimum_useful"] else "MISSED",
        "maximum_p95_attempt_ns": _maximum_status(
            Fraction(p95["lower"]), Fraction(p95["upper"]) if p95["upper"] is not None else None,
            targets["maximum_p95_attempt_ns"]),
        "maximum_attempt_peak_python_bytes": _maximum_status(
            peak, peak if aggregate["memory_observed_count"] == len(rows) else None,
            targets["maximum_attempt_peak_python_bytes"]),
    }
    startup_rows = []
    for startup in startups:
        low = plan["startup_timeout_ns"] if startup["status"] == "STARTUP_TIMEOUT" else 0
        high = None
        if startup["status"] == "READY":
            low = high = startup["elapsed_ns"]
        startup_rows.append({"low": low, "high": high})
    startup_cost = sum(row["elapsed_ns"] or 0 for row in startups)
    observed_cost = aggregate["sum_observed_parent_ns"] + startup_cost
    useful = aggregate["useful"]
    return {
        "overall": aggregate,
        "groups": groups,
        "targets": statuses,
        "observed_parent_cost_ns_per_useful_output": format_q(Fraction(observed_cost, useful)) if useful else None,
        "observed_startup_ns": startup_cost,
        "p50_startup_ns": _bounds(startup_rows, "low", "high", Fraction(1, 2)),
        "p95_startup_ns": _bounds(startup_rows, "low", "high", Fraction(19, 20)),
        "all_targets_met": all(status == "MET" for status in statuses.values()),
    }


def workload_hardware():
    """Portable observation used by both measurement and execution preflight."""
    return {"python": platform.python_version(), "system": platform.system(), "machine": platform.machine()}


def measure_workload(protocol: bytes, *, adopted_digest: str, jobs, inputs):
    """Run every adopted case; jobs are supplied by host, original bytes by digest."""
    return _measure_workload(protocol, adopted_digest, jobs, inputs, None)


def measure_workload_with_originals(protocol: bytes, *, adopted_digest: str, jobs, inputs,
                                    maximum_output_bytes: int, maximum_total_output_bytes: int,
                                    on_completed_attempt=None):
    """Retain successful worker outputs from the measured attempts by their raw digests."""
    require(type(maximum_output_bytes) is int and type(maximum_total_output_bytes) is int
            and 0 < maximum_output_bytes <= maximum_total_output_bytes, "PERFORMANCE_ORIGINAL_OUTPUT_LIMIT")
    require(on_completed_attempt is None or callable(on_completed_attempt), "PERFORMANCE_ORIGINAL_OUTPUT")
    originals = _CompletedOriginals(maximum_output_bytes, maximum_total_output_bytes, {}, on_completed_attempt)
    report = _measure_workload(protocol, adopted_digest, jobs, inputs, originals)
    return report, originals.files


def _measure_workload(protocol, adopted_digest, jobs, inputs, originals):
    p = _protocol(protocol,adopted_digest)
    require(type(jobs) is dict and type(inputs) is dict, "PERFORMANCE_HOST_INPUTS")
    attempts, starts = [], []
    jobs, inputs = dict(jobs), dict(inputs)
    output_directories = set()
    launch_contexts = {}
    for case in p["cases"]:
        raw = inputs.get(case["input"])
        require(type(raw) is bytes and raw_digest(raw) == case["input"],"PERFORMANCE_ORIGINAL_INPUT")
        binding = jobs.get(case["job"])
        require(binding is None or type(binding) is HostJob and binding.identity() == case["implementation"],
                "PERFORMANCE_HOST_JOB_CHANGED")
        if binding is not None:
            if binding.launch_context is not None:
                launch_contexts[case["id"]] = raw_digest(binding.launch_context)
            numbered = binding.attempt_output_directories
            require(type(numbered) is tuple and (not numbered or binding.output_directory is None),
                    "PERFORMANCE_HOST_OUTPUT_DIRECTORY")
            directories = numbered if binding.output_directory is None else (binding.output_directory,)
            if directories:
                require(case["sessions"] == 1 and len(directories) == case["warm_repetitions"] + 1
                        and all(isinstance(directory, Path) and directory.is_absolute() for directory in directories)
                        and len(set(directories)) == len(directories) and output_directories.isdisjoint(directories),
                        "PERFORMANCE_HOST_OUTPUT_DIRECTORY")
                output_directories.update(directories)
    for case in p["cases"]:
        raw = inputs[case["input"]]
        inventory = [_row(s) for s in _inventory(case)]
        width = 1+case["warm_repetitions"]
        for index in range(0,len(inventory),width):
            starts.append(_run_session(inventory[index:index+width],case,raw,jobs.get(case["job"]),p,originals))
        attempts.extend(inventory)
    report = {"format":REPORT,"protocol_digest":adopted_digest,"attempts":attempts,"startups":starts,
              "summary":_derive(p,attempts,starts),"scope":dict(SCOPE),
              "host":workload_hardware()}
    if launch_contexts:
        report["launch_contexts"] = launch_contexts
    return {**report,"report_digest":_hash(report)}


def validate_workload_report(protocol: bytes, *, adopted_digest: str, report: bytes, expected_launch_contexts=None):
    """Verify retained arithmetic and complete planned inventory against the adopted protocol."""
    p = _protocol(protocol, adopted_digest)
    data = decode(report)
    report_fields = {"format","protocol_digest","attempts","startups","summary","scope","host","report_digest"}
    if expected_launch_contexts is not None:
        require(type(data) is dict and type(expected_launch_contexts) is dict and expected_launch_contexts
                and expected_launch_contexts.keys() <= {case["id"] for case in p["cases"]}
                and all(map(_digest, expected_launch_contexts.values()))
                and data.get("launch_contexts") == expected_launch_contexts, "PERFORMANCE_HOST_LAUNCH_CONTEXT")
        report_fields.add("launch_contexts")
    _fields(data, report_fields, "PERFORMANCE_REPORT")
    require(data["format"] == REPORT and data["protocol_digest"] == adopted_digest
            and _hash({k:v for k,v in data.items() if k != "report_digest"}) == data["report_digest"],
            "PERFORMANCE_REPORT_BINDING")
    require(data["scope"] == SCOPE, "PERFORMANCE_REPORT_SCOPE")
    _fields(data["host"], {"python","system","machine"}, "PERFORMANCE_HOST")
    require(all(type(v) is str and v for v in data["host"].values()), "PERFORMANCE_HOST")
    inventory = [item for case in p["cases"] for item in _inventory(case)]
    rows = data["attempts"]
    require(type(rows) is list and len(rows) == len(inventory), "PERFORMANCE_ATTEMPT_INVENTORY")
    start_rows = data["startups"]
    expected_starts = [(c["id"],s) for c in p["cases"] for s in range(c["sessions"])]
    require(type(start_rows) is list and len(start_rows) == len(expected_starts), "PERFORMANCE_STARTUP_INVENTORY")
    starts = {}
    for s,key in zip(start_rows,expected_starts):
        _fields(s, {"case","session","status","elapsed_ns"}, "PERFORMANCE_STARTUP")
        require(type(s["session"]) is int and (s["case"],s["session"]) == key
                and s["status"] in {"UNSUPPORTED","READY","STARTUP_FAILED","STARTUP_TIMEOUT"},
                "PERFORMANCE_STARTUP_INVENTORY")
        require((s["elapsed_ns"] is None if s["status"] == "UNSUPPORTED" else _count(s["elapsed_ns"])),
                "PERFORMANCE_STARTUP_TIMING")
        if s["status"] == "STARTUP_TIMEOUT":
            require(s["elapsed_ns"] >= p["startup_timeout_ns"], "PERFORMANCE_STARTUP_TIMING")
        if s["status"] == "READY":
            require(s["elapsed_ns"] <= p["startup_timeout_ns"], "PERFORMANCE_STARTUP_TIMING")
        starts[key] = s["status"]

    stopped = set()
    for row,spec in zip(rows,inventory):
        _fields(row, set(_row(spec)), "PERFORMANCE_ATTEMPT_FIELDS")
        require(canonical({k:row[k] for k in spec}) == canonical(spec), "PERFORMANCE_ATTEMPT_INVENTORY")
        key = (row["case"],row["session"])
        status = row["status"]
        require(type(status) is str and status in TERMINAL | OTHER,"PERFORMANCE_ATTEMPT_STATUS")
        require(_count(row["latency_lower_ns"]) and
                (row["latency_upper_ns"] is None or _count(row["latency_upper_ns"])),
                "PERFORMANCE_TIMING")
        require(row["diagnostic"] is None or type(row["diagnostic"]) is str, "PERFORMANCE_DIAGNOSTIC")
        if starts[key] == "UNSUPPORTED":
            require(status == "UNSUPPORTED" and row["diagnostic"] == "HOST_JOB_UNAVAILABLE",
                    "PERFORMANCE_AVAILABILITY")
        elif key in stopped:
            require(status == "NOT_STARTED", "PERFORMANCE_WORKER_REUSE")
        elif starts[key] != "READY":
            require(status == starts[key], "PERFORMANCE_STARTUP_STATUS")
            stopped.add(key)
        else:
            require(status not in {"STARTUP_TIMEOUT","STARTUP_FAILED","NOT_STARTED"},
                    "PERFORMANCE_WORKER_REUSE")
        if status in TERMINAL and starts[key] == "READY":
            require(_count(row["parent_ns"]) and row["parent_ns"] <= p["attempt_timeout_ns"]
                    and _count(row["wall_time_ns"]) and _count(row["cpu_time_ns"])
                    and row["latency_lower_ns"] == row["latency_upper_ns"] == row["parent_ns"],
                    "PERFORMANCE_TIMING")
            require(all(row[k] is None or _count(row[k]) for k in ("peak_memory_bytes","worker_rss_high_water_bytes")),
                    "PERFORMANCE_MEMORY")
            require(_digest(row["result_digest"]) or (status == "FAILED" and row["result_digest"] is None),
                    "PERFORMANCE_RESULT_DIGEST")
        else:
            require(row["result_digest"] is None and all(row[k] is None for k in MEASUREMENTS)
                    and row["latency_upper_ns"] is None,"PERFORMANCE_CENSORED_ATTEMPT")
            lower = p["attempt_timeout_ns"] if status == "TIMED_OUT" else 0
            require(type(row["latency_lower_ns"]) is int and row["latency_lower_ns"] == lower,
                    "PERFORMANCE_CENSORED_ATTEMPT")
            if status in {"TIMED_OUT","WORKER_LOST"}:
                stopped.add(key)
                require(_count(row["parent_ns"]) and row["parent_ns"] >= lower,"PERFORMANCE_CENSORED_ATTEMPT")
            else:
                require(row["parent_ns"] is None, "PERFORMANCE_CENSORED_ATTEMPT")
    require(canonical(data["summary"]) == canonical(_derive(p,rows,start_rows)), "PERFORMANCE_SUMMARY")
    return data


def assess_workload_feedback_cost(
    protocol: bytes, *, adopted_digest: str, report: bytes, report_sha256: str,
):
    """Derive observed feedback cost from one independently selected workload report."""
    require(type(report) is bytes and _digest(report_sha256) and raw_digest(report) == report_sha256,
            "PERFORMANCE_OBSERVATION_PIN")
    observation = validate_workload_report(protocol, adopted_digest=adopted_digest, report=report)
    plan = decode(protocol)
    cases = {case["id"]: case for case in plan["cases"]}
    summary = observation["summary"]
    selected_rows = {}
    for row in observation["attempts"]:
        selected_rows.setdefault((row["role"], row["phase"]), []).append(row)
    groups = {
        role: {
            phase: _summary(selected_rows[role, phase], cases) if (role, phase) in selected_rows else None
            for phase in ("cold", "warm")
        }
        for role in ("producer", "verifier")
    }
    useful_verifications = summary["groups"]["role"].get("verifier", {}).get("useful", 0)
    observed_parent_ns = summary["overall"]["sum_observed_parent_ns"] + summary["observed_startup_ns"]
    return {
        "format": "scicert-host-job-feedback-cost/1",
        "task": plan["task"],
        "protocol_digest": adopted_digest,
        "report_sha256": report_sha256,
        "host": observation["host"],
        "scope": observation["scope"],
        "attempts_by_role_and_phase": groups,
        "targets": summary["targets"],
        "observed_parent_ns": observed_parent_ns,
        "observed_startup_ns": summary["observed_startup_ns"],
        "useful_verifier_outputs": useful_verifications,
        "observed_parent_ns_per_useful_verifier_output": (
            format_q(Fraction(observed_parent_ns, useful_verifications)) if useful_verifications else None
        ),
        "complete_attempt_timings": all(row["latency_upper_ns"] is not None for row in observation["attempts"]),
        "all_worker_sessions_ready": all(row["status"] == "READY" for row in observation["startups"]),
    }
