"""Bounded identity and optional copy of an already-opened original."""

import hashlib

from ..core.errors import require


_CHUNK_BYTES = 1024 * 1024


def _measure(stream, limit, diagnostic, output=None):
    hasher = hashlib.sha256()
    size = 0
    while chunk := stream.read(min(_CHUNK_BYTES, limit - size + 1)):
        size += len(chunk)
        require(size <= limit, diagnostic)
        hasher.update(chunk)
        if output is not None:
            output.write(chunk)
    return "sha256:" + hasher.hexdigest(), size
