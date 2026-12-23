"""Bounded supervision for verifier-owned Lean compiler processes."""

import os
from selectors import DefaultSelector, EVENT_READ
import signal
import subprocess
from time import monotonic_ns, sleep

from .errors import VerificationError, require


COMPILER_DIAGNOSTIC_BYTES = 4 * 1024 * 1024


def _compiler_exited(pid):
    event = os.waitid(os.P_PID, pid, os.WEXITED | os.WNOHANG | os.WNOWAIT)
    return event is not None and event.si_pid == pid


def _reap_compiler(child):
    """Keep the leader unreaped until its process group has been signalled."""
    group_error = None
    try:
        os.killpg(child.pid, signal.SIGKILL)
    except ProcessLookupError:
        pass
    except PermissionError as error:
        # A group with only an exited leader can return EPERM on macOS.
        if not _compiler_exited(child.pid):
            group_error = error
            try:
                os.kill(child.pid, signal.SIGKILL)
            except ProcessLookupError:
                pass
    _, status, usage = os.wait4(child.pid, 0)
    child.returncode = os.waitstatus_to_exitcode(status)
    if group_error is not None:
        raise VerificationError("LEAN_PROCESS_GROUP_SIGNAL", "Could not terminate Lean's process group") from group_error
    return usage


def _compiler_process(command, *, cwd, environment, timeout, diagnostic_limit, raw_output=False):
    """Supervise an owned compiler process group and collect bounded output."""
    require(all(hasattr(os, name) for name in ("wait4", "waitid", "killpg", "WNOWAIT")),
            "UNSUPPORTED_LEAN_PROCESS_PLATFORM")
    started = monotonic_ns()
    deadline = None if timeout is None else started + int(timeout * 1_000_000_000)
    output = [bytearray(), bytearray()]
    captured = 0
    termination = None
    with DefaultSelector() as selector, subprocess.Popen(
        command, cwd=cwd, env=environment, stdin=subprocess.DEVNULL,
        stdout=subprocess.PIPE, stderr=subprocess.PIPE, start_new_session=True,
    ) as child:
        try:
            selector.register(child.stdout, EVENT_READ, 0)
            selector.register(child.stderr, EVENT_READ, 1)
            while selector.get_map() and termination is None:
                remaining = None if deadline is None else (deadline - monotonic_ns()) / 1_000_000_000
                if remaining is not None and remaining <= 0:
                    termination = "timeout"
                    break
                # A descendant can retain the pipe after a deadline-free
                # compiler exits. Poll for that exit without imposing a time cap.
                ready = selector.select(0.05 if remaining is None else remaining)
                if remaining is None and not ready and _compiler_exited(child.pid):
                    break
                for key, _ in ready:
                    available = diagnostic_limit - captured
                    data = os.read(key.fd, min(65_536, available + 1))
                    if not data:
                        selector.unregister(key.fileobj)
                    elif len(data) > available:
                        output[key.data].extend(data[:available])
                        termination = "diagnostic-limit"
                        break
                    else:
                        output[key.data].extend(data)
                        captured += len(data)

            while termination is None:
                remaining = None if deadline is None else (deadline - monotonic_ns()) / 1_000_000_000
                if remaining is not None and remaining <= 0:
                    termination = "timeout"
                    break
                if _compiler_exited(child.pid):
                    break
                sleep(0.005 if remaining is None else min(0.005, remaining))
        finally:
            usage = _reap_compiler(child)
    elapsed = monotonic_ns() - started
    stdout, stderr = (bytes(stream) if raw_output else stream.decode("utf-8", errors="replace")
                      for stream in output)
    result = subprocess.CompletedProcess(command, child.returncode, stdout, stderr)
    return result, usage, elapsed, termination


def compiler_resource_exhausted(diagnostics):
    return any(marker in diagnostics.lower() for marker in [
        'stack overflow detected', 'maximum recursion depth', 'maximum number of heartbeats',
        'out of memory', 'memory allocation failed'])

def require_compiler_success(exit_code, diagnostics, failure_code):
    if exit_code == 0:
        return
    if compiler_resource_exhausted(diagnostics):
        raise VerificationError('RESOURCE_LIMIT',diagnostics[-4000:])
    raise VerificationError(failure_code,diagnostics[-4000:])
