"""Experimental implementation of the SciCert 1.0 design.

Individual features are admitted explicitly. This package does not declare
full language conformance or scientific qualification.
"""

LANGUAGE_VERSION = "1.0"
FULL_CONFORMANCE_ESTABLISHED = False


# Capture before importing any sibling module. A runtime imported before the
# compiler must not be attributed to source bytes changed later in the process.
from pathlib import Path as _Path
from hashlib import sha256 as _sha256
from types import MappingProxyType as _MappingProxyType
from scicert import _LANGUAGE_SHARED_INITIAL_IDENTITY


def _frontend_identity():
    package = _Path(__file__).parent
    root = package.parents[2]
    shared = [root / name for name in _LANGUAGE_SHARED_INITIAL_IDENTITY]
    return {str(path.relative_to(root)): "sha256:" + _sha256(path.read_bytes()).hexdigest()
            for path in sorted([*package.glob("*.py"), *shared])}


_INITIAL_FRONTEND_IDENTITY = _MappingProxyType({**_frontend_identity(), **_LANGUAGE_SHARED_INITIAL_IDENTITY})
