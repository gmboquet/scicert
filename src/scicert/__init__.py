"""SciCert: composable scientific certificates and scoped assurance cases."""
__version__ = "0.2.0b2"

# Pin shared frontend dependencies before any child package can import them.
# Only source identity is captured here; this does not load scientific modules.
from pathlib import Path as _Path
from hashlib import sha256 as _sha256
from types import MappingProxyType as _MappingProxyType

_package = _Path(__file__).parent
_LANGUAGE_SHARED_INITIAL_IDENTITY = _MappingProxyType({
    "scicert/" + name: "sha256:" + _sha256((_package / name).read_bytes()).hexdigest()
    for name in ("__init__.py", "language/lowering.py", "language/syntax.py", "language/typed_ir.py",
                 "core/measures.py", "core/types.py", "core/errors.py", "numerics/rational.py",
                 "numerics/ieee.py")
})

# Scientific profiles call checkers outside the language frontend. Capture the
# package identity before a consumer can import one of those Python modules.
from .core.identity import build_identity as _build_identity

_INITIAL_SCIENTIFIC_BUILD = _build_identity()
