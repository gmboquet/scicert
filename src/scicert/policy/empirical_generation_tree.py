"""Review the selected cgroup originals for one empirical verifier execution."""

from fractions import Fraction
import re

from ..core.codec import decode
from ..core.errors import require
from ..core.errors import VerificationError
from ..evidence.retained_json import _host_json
from ..evidence.geolean_handoff_common import LIMITS, fields

from ..evidence.workload_measurement import RetainedHostJob, _digest
from ..numerics.rational import format_q, rational


POLICY = "scicert-empirical-member-linux-tree-policy/1"
START = "scicert-empirical-member-linux-tree-start/1"
SESSION = "scicert-empirical-member-linux-tree-session/1"
TERMINAL = "scicert-empirical-member-linux-tree-terminal/1"
FULL_SCOPE_TERMINAL = "scicert-empirical-full-scope-linux-tree-terminal/1"
FULL_SCOPE_ENVIRONMENT = "scicert-empirical-full-scope-verifier-job-environment/1"
FULL_SCOPE_JOB = "scicert.policy.empirical_generation_worker.run_full_scope_empirical_verifier"
FULL_SCOPE_INPUTS = ("request_sha256", "return_sha256", "proposition_approval_sha256")
FULL_SCOPE_OUTPUTS = ("proof_capture_sha256", "type_receipt_sha256")
SHARED_POLICY_ORIGINALS = ("host_sha256", "supervisor_sha256", "job_source_sha256")
SESSION_TERMINATIONS = ("EXITED", "WALL_LIMIT", "MEMORY_LIMIT", "PROCESS_LIMIT", "CLEANUP_INCOMPLETE",
                        "DESCENDANTS_REMAINED_AFTER_LEADER", "INTERRUPTED")
_CODE = "EMPIRICAL_GENERATION_MEMBER_RESOURCES_TREE"
_SECOND = 1_000_000_000
_COUNTER_FIELDS = {
    "cpu_microseconds": ("cpu.stat", "usage_usec"),
    "memory_limit_hits": ("memory.events", "max"),
    "oom_events": ("memory.events", "oom"),
    "oom_kills": ("memory.events", "oom_kill"),
    "pid_limit_hits": ("pids.events", "max"),
}


COUNTERS = ("cgroup.events", "cpu.stat", "memory.peak", "memory.events", "pids.events")
_TRACE = "I09_NATIVE_CONTROL_TRACE"


def _read_runtime_json(raw, code):
    """Only read a selected, bounded record. Never launch an observer."""
    require(type(raw) is bytes and len(raw) <= LIMITS.bytes, code)
    try:
        return _host_json(raw)
    except VerificationError as error:
        raise VerificationError(code) from error


def _decimal_count(text):
    require(isinstance(text, str) and re.fullmatch("[0-9]{1,20}", text), _TRACE)
    return int(text)


def _counter(original, file, field):
    require(type(original) is dict and type(original.get(file)) is str, _TRACE)
    found = None
    for line in original[file].splitlines():
        parts = line.split()
        if parts and parts[0] == field:
            require(found is None and len(parts) == 2, _TRACE)
            found = _decimal_count(parts[1])
    require(found is not None, _TRACE)
    return found


def _scalar_counter(original, field):
    require(type(original) is dict and type(original.get(field)) is str, _TRACE)
    return _decimal_count(original[field].strip())


def _reserve(occupied, *pins):
    require(all(map(_digest, pins)) and len(pins) == len(set(pins)) and occupied.isdisjoint(pins), _CODE + "_ALIASES")
    occupied.update(pins)


def _read_policy(pin, read, occupied, case, observed, proof_environment, full_scope, shared_inputs):
    policy = fields(decode(read(pin, LIMITS.bytes), LIMITS), (
        "format", "host_sha256", "supervisor_sha256", "job_entry", "job_source_sha256", "job_environment_sha256",
        "wall_limit_ns", "memory_max_bytes", "pids_max",
    ), _CODE + "_POLICY")
    require(policy["format"] == POLICY and all(type(policy[name]) is int and policy[name] > 0
            for name in ("wall_limit_ns", "memory_max_bytes", "pids_max")), _CODE + "_POLICY")
    roles = (*SHARED_POLICY_ORIGINALS, "job_environment_sha256")
    pins = [policy[name] for name in roles]
    require(all(map(_digest, pins)) and len(set(pins)) == len(pins), _CODE + "_ALIASES")
    _reserve(occupied, *(policy[name] for name in roles if name not in SHARED_POLICY_ORIGINALS
                         or shared_inputs is None or shared_inputs.get(name) != policy[name]))
    for name in ("host_sha256", "supervisor_sha256"):
        read(policy[name], LIMITS.bytes)
    environment = decode(read(policy["job_environment_sha256"], LIMITS.bytes), LIMITS)
    require(type(environment) is dict and all(environment.get(name) == expected for name, expected in (
        ("checker_build", observed["checker_build"]), ("registry_sha256", observed["registry_sha256"]),
        ("runner_sha256", observed["runner_sha256"]), ("proof_environment_sha256", proof_environment),
    )) and _digest(proof_environment), _CODE + "_ENVIRONMENT")
    if full_scope is not None:
        require(policy["job_entry"] == FULL_SCOPE_JOB and environment.get("format") == FULL_SCOPE_ENVIRONMENT
                and all(environment.get(role) == full_scope[role] for role in FULL_SCOPE_INPUTS),
                _CODE + "_FULL_SCOPE_ENVIRONMENT")
    job = RetainedHostJob(policy["job_entry"], read(policy["job_source_sha256"], LIMITS.bytes),
                          policy["job_environment_sha256"])
    require(job.identity() == case["implementation"], _CODE + "_JOB")
    return policy


def _derive_counters(start, session, policy, attempt):
    before = fields(start["kernel_before"], COUNTERS, _CODE + "_COUNTERS")
    after = fields(session["kernel_after"], COUNTERS, _CODE + "_COUNTERS")
    baseline = {label: _counter(before, file, name) for label, (file, name) in _COUNTER_FIELDS.items()}
    counters = {label: _counter(after, file, name) - baseline[label] for label, (file, name) in _COUNTER_FIELDS.items()}
    peak = _scalar_counter(after, "memory.peak")
    before_populated = _counter(before, "cgroup.events", "populated")
    after_populated = _counter(after, "cgroup.events", "populated")
    require(not any(baseline.values()) and all(0 <= value < 2**63 for value in counters.values())
            and counters["cpu_microseconds"] > 0
            and counters["cpu_microseconds"] * 1000 + 999 >= attempt["cpu_time_ns"]
            and 0 < peak < 2**63 and _scalar_counter(before, "memory.peak") == 0
            and before_populated == 0 and after_populated in (0, 1), _CODE + "_COUNTERS")
    required_ceiling = {"memory.max": policy["memory_max_bytes"], "memory.swap.max": 0,
                        "memory.oom.group": 1, "pids.max": policy["pids_max"]}
    ceilings = fields(start["effective_ceiling_files"], required_ceiling, _CODE + "_CEILINGS")
    require(all(type(ceilings[key]) is int and ceilings[key] == value for key, value in required_ceiling.items()),
            _CODE + "_CEILINGS")
    require(type(session["cleanup_complete"]) is bool and type(session["descendants_after_leader_exit"]) is bool
            and (not session["cleanup_complete"] or after_populated == 0), _CODE + "_CLEANUP")
    return {**counters, "peak_charged_memory_bytes": peak, "final_populated": after_populated}


def review_process_tree(observed, *, case, attempt, cold_wall, budget, proof_environment, read, occupied,
                        full_scope=None, shared_inputs=None):
    """Reconcile one signed startup, isolated workload terminal output and final cgroup snapshot."""
    policy_pin, start_pin, session_pin, terminal_pin = (observed[key] for key in (
        "tree_policy_sha256", "tree_start_sha256", "tree_session_sha256", "tree_terminal_sha256",
    ))
    _reserve(occupied, start_pin, session_pin, terminal_pin)
    policy = _read_policy(policy_pin, read, occupied, case, observed, proof_environment, full_scope, shared_inputs)
    start = fields(_read_runtime_json(read(start_pin, LIMITS.bytes), _CODE), (
        "format", "policy_sha256", "protocol_sha256", "packet_sha256", "proof_report_sha256",
        "job_implementation", "session_nonce", "group_identity", "launcher_pid", "started_at_unix_ns",
        "released_at_unix_ns", "effective_ceiling_files", "kernel_before",
    ), _CODE + "_START")
    require(start["format"] == START and (start["policy_sha256"], start["protocol_sha256"], start["packet_sha256"],
            start["proof_report_sha256"], start["job_implementation"]) == (
                policy_pin, observed["protocol_sha256"], case["input"], attempt["result_digest"], case["implementation"],
            ), _CODE + "_START")
    nonce, launcher = start["session_nonce"], start["launcher_pid"]
    _reserve(occupied, nonce)
    group = fields(start["group_identity"], ("boot_id", "device", "inode"), _CODE + "_GROUP")
    require(type(launcher) is int and launcher > 0 and type(group["boot_id"]) is str
            and re.fullmatch(r"[0-9a-f]{8}(?:-[0-9a-f]{4}){3}-[0-9a-f]{12}", group["boot_id"])
            and all(type(group[name]) is int and group[name] > 0 for name in ("device", "inode")), _CODE + "_GROUP")

    subject = {"startup_sha256": start_pin, "policy_sha256": policy_pin, "session_nonce": nonce,
               "group_identity": group, "launcher_pid": launcher}
    outputs = {} if full_scope is None else {role: full_scope[role] for role in FULL_SCOPE_OUTPUTS}
    terminal = fields(decode(read(terminal_pin, LIMITS.bytes), LIMITS), (
        "format", "startup_sha256", "session_nonce", "launcher_pid", "workload_report_sha256", "proof_report_sha256", *outputs,
    ), _CODE + "_RESULT")
    require(terminal == {"format": TERMINAL if full_scope is None else FULL_SCOPE_TERMINAL,
                         "startup_sha256": start_pin, "session_nonce": nonce,
                         "launcher_pid": launcher, "workload_report_sha256": observed["workload_report_sha256"],
                         "proof_report_sha256": attempt["result_digest"], **outputs}
            and type(terminal["launcher_pid"]) is int, _CODE + "_RESULT")
    session = fields(_read_runtime_json(read(session_pin, LIMITS.bytes), _CODE), (
        "format", *subject, "terminal_sha256", "termination", "returncode", "cleanup_complete",
        "descendants_after_leader_exit", "finished_at_unix_ns", "wall_through_cleanup_ns", "kernel_after",
    ), _CODE + "_SESSION")
    require(session["format"] == SESSION and all(session[key] == value for key, value in subject.items())
            and type(session["launcher_pid"]) is int and session["terminal_sha256"] == terminal_pin
            and all(type(session["group_identity"][name]) is int for name in ("device", "inode"))
            and session["termination"] in SESSION_TERMINATIONS
            and (session["returncode"] is None or type(session["returncode"]) is int), _CODE + "_SESSION")
    started, released = start["started_at_unix_ns"], start["released_at_unix_ns"]
    finished, elapsed = session["finished_at_unix_ns"], session["wall_through_cleanup_ns"]
    require(all(type(value) is int for value in (started, released, finished, elapsed))
            and observed["started_at"] <= started // _SECOND <= released // _SECOND
            and started <= released <= finished and finished // _SECOND <= observed["finished_at"]
            and 0 < cold_wall <= elapsed <= finished - started and cold_wall <= finished - released,
            _CODE + "_CHRONOLOGY")
    counters = _derive_counters(start, session, policy, attempt)
    seconds = Fraction(elapsed, _SECOND)
    adverse = []
    if seconds > rational(budget["maximum_seconds"]) or elapsed > policy["wall_limit_ns"] or session["termination"] == "WALL_LIMIT":
        adverse.append("EXECUTION_TIME_BUDGET_EXCEEDED")
    if (counters["peak_charged_memory_bytes"] > min(budget["maximum_memory_bytes"], policy["memory_max_bytes"])
            or counters["memory_limit_hits"] or counters["oom_events"] or counters["oom_kills"]
            or session["termination"] == "MEMORY_LIMIT"):
        adverse.append("EXECUTION_MEMORY_BUDGET_EXCEEDED")
    if counters["pid_limit_hits"] or session["termination"] == "PROCESS_LIMIT":
        adverse.append("PROCESS_TREE_TASK_LIMIT_HIT")
    complete = (session["termination"] == "EXITED" and session["returncode"] == 0 and session["cleanup_complete"]
                and not session["descendants_after_leader_exit"] and counters["final_populated"] == 0)
    return {
        "status": ("RESOURCE_LIMIT_EXCEEDED" if adverse else "PROCESS_TREE_BUDGET_CHECKED" if complete
                   else "PROCESS_TREE_CONTAINMENT_UNESTABLISHED"),
        "resource_budget_established": complete and not adverse, "limits_exceeded": adverse,
        "memory_scope": "LINUX_CGROUP_V2_CHARGED_PEAK", "elapsed_scope": "SUPERVISED_VERIFIER_THROUGH_CLEANUP",
        "supervised_elapsed_seconds": format_q(seconds), "termination": session["termination"],
        "cleanup_complete": session["cleanup_complete"], "cgroup_identity": group, "session_nonce": nonce,
        "tree_policy_sha256": policy_pin, "tree_start_sha256": start_pin, "tree_session_sha256": session_pin,
        "tree_terminal_sha256": terminal_pin, "process_tree_counters": counters,
        "applies_to": "INDEPENDENTLY_OBSERVED_SELECTED_VERIFIER_INVOCATION",
    }
