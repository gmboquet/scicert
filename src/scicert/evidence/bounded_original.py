"""Bounded original-file reads for host-selected replay inputs.

Callers select the containing directory and independently verify the byte
identity. The reader refuses a linked leaf, bounds the regular file and
checks its length and descriptor timestamps across the read.
"""
import os
import stat

from ..core.errors import VerificationError, require


def _read_file(path, limit, code):
    try:
        descriptor = os.open(path, os.O_RDONLY | os.O_NOFOLLOW | os.O_NONBLOCK)
    except OSError as error:
        raise VerificationError(code, path=str(path)) from error
    with os.fdopen(descriptor, "rb") as stream:
        before = os.fstat(stream.fileno())
        require(stat.S_ISREG(before.st_mode) and 0 < before.st_size <= limit, code, str(path))
        raw = stream.read(before.st_size + 1)
        after = os.fstat(stream.fileno())
        require(len(raw) == before.st_size and before.st_mtime_ns == after.st_mtime_ns
                and before.st_ctime_ns == after.st_ctime_ns, code, str(path))
    return raw
