"""Resource measurements and lifecycle operations for host-owned spawned workers."""
from contextlib import contextmanager, suppress
from fractions import Fraction
import os
import signal
import sys
import time
import tracemalloc

from .errors import require


def process_rss_high_water_bytes():
    if sys.platform != "darwin" and not sys.platform.startswith("linux"):
        return None
    try:
        import resource
        rss = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss
    except (ImportError, OSError):
        return None
    return peak_rss_bytes(sys.platform, int(rss))


def peak_rss_bytes(platform, count):
    """Normalize the original Linux KiB or macOS byte counter."""
    if platform == "darwin":
        return count
    if platform.startswith("linux"):
        return count * 1024
    return None


def wait4_usage(platform, usage):
    """Snapshot the original CPU and RSS counters of a reaped worker."""
    return {
        "platform": platform, "user_cpu_ns": round(usage.ru_utime * 1_000_000_000),
        "system_cpu_ns": round(usage.ru_stime * 1_000_000_000), "peak_rss": usage.ru_maxrss,
    }


def process_resource_snapshot():
    """Read harness counters and CPU charged when child processes were reaped."""
    child_cpu = None
    try:
        import resource
        children = resource.getrusage(resource.RUSAGE_CHILDREN)
        child_cpu = round((children.ru_utime + children.ru_stime) * 1_000_000_000)
    except (ImportError, OSError):
        pass
    return {
        "wall": time.perf_counter_ns(),
        "cpu": time.process_time_ns(),
        "reaped_child_cpu": child_cpu,
        "rss_high_water": process_rss_high_water_bytes(),
    }


@contextmanager
def worker_measurements():
    """Elapsed time, this process's CPU, and Python allocations for one invocation."""
    result = {}
    wall, cpu = time.perf_counter_ns(), time.process_time_ns()
    try:
        tracemalloc.start()
        supported = True
    except (RuntimeError, MemoryError):
        supported = False
    try:
        yield result
    finally:
        result.update(wall_time_ns=time.perf_counter_ns()-wall, cpu_time_ns=time.process_time_ns()-cpu)
        peak = None
        if supported:
            try:
                peak = tracemalloc.get_traced_memory()[1]
            except (RuntimeError, MemoryError):
                pass
            finally:
                tracemalloc.stop()
        result["peak_memory_bytes"] = peak


def exact_percentile(values: list[int], quantile: Fraction) -> Fraction:
    """Exact linear interpolation at (n - 1) * q."""
    require(type(values) is list and values and all(type(v) is int and v >= 0 for v in values),
            "W51_RUNTIME_SAMPLES")
    require(type(quantile) is Fraction and 0 <= quantile <= 1, "W51_RUNTIME_QUANTILE")
    ordered = sorted(values)
    position = (len(ordered)-1)*quantile
    lower = position.numerator // position.denominator
    upper = -((-position.numerator) // position.denominator)
    return ordered[lower] + (ordered[upper]-ordered[lower])*(position-lower)


def isolate_worker():
    """Detach a spawned worker before it can start ordinary subprocesses."""
    if os.name == "posix":
        os.setsid()


def worker_group(process):
    """Confirm the kernel-selected group after the worker signals readiness."""
    if os.name != "posix":
        return None
    pid = process.pid
    with suppress(ProcessLookupError):
        if os.getpgid(pid) == pid:
            return pid
    require(False, "HOST_WORKER_PROCESS_GROUP")


def _kill_worker_group(pid, group):
    if group != pid or os.name != "posix":
        return False
    try:
        if hasattr(os, "waitid"):
            # A crashed leader can be absent from getpgid() while its children
            # are still in the group. Confirm it is our unreaped child.
            os.waitid(os.P_PID, pid, os.WEXITED | os.WNOHANG | os.WNOWAIT)
        elif os.getpgid(pid) != pid:
            return False
        os.killpg(group, signal.SIGKILL)
    except (ChildProcessError, ProcessLookupError, PermissionError):
        # Darwin may deny a signal to a group containing only its exited leader.
        # The worker still needs ordinary reaping when group signaling fails.
        return False
    return True


def close_worker(process, connection, *, terminate=False, group=None):
    """Reap the worker and cancel its verified group on failed shutdown."""
    pid = process.pid
    if pid is not None and terminate:
        # Signal before is_alive() or join() can reap the group leader.
        if not _kill_worker_group(pid, group) and process.is_alive():
            process.terminate()
    connection.close()
    if pid is not None:
        process.join(timeout=5)
        if process.is_alive():
            if not _kill_worker_group(pid, group):
                with suppress(ProcessLookupError):
                    process.kill()
            process.join()
    process.close()
