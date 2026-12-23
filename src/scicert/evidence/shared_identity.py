"""Byte identities for retained evidence and host-selected validators."""
import hashlib
import re
import inspect
import json
import marshal
from pathlib import Path
from typing import Any

from ..core.codec import raw_digest
from ..core.errors import VerificationError, require


DIGEST = re.compile(r"sha256:[0-9a-f]{64}")


TERMINAL_OUTPUT_PATHS = frozenset({
    "release/project-acceptance.json",
    "release/assurance-case.json",
})


def _document_digest(value: Any) -> str:
    encoded = json.dumps(value, sort_keys=True, separators=(",", ":"), ensure_ascii=False).encode()
    return "sha256:" + hashlib.sha256(encoded).hexdigest()


def validator_identity(validator: Any) -> dict[str, str]:
    """Identify the exact admitted callable and its current source bytes.

    Python code identities are process/runtime specific, which is intentional:
    the closure also binds the evaluated runtime generation. Unidentifiable
    callable objects cannot silently become admitted semantic validators.
    """
    try:
        code = validator.__code__
        module = validator.__module__
        qualname = validator.__qualname__
        source_path = inspect.getsourcefile(validator)
        require(type(source_path) is str and source_path, "SEMANTIC_VALIDATOR_IDENTITY")
        raw = Path(source_path).read_bytes()
        code_bytes = marshal.dumps(code)
    except (AttributeError, OSError, TypeError, ValueError) as error:
        raise VerificationError("SEMANTIC_VALIDATOR_IDENTITY") from error
    require(
        callable(validator) and type(module) is str and module
        and type(qualname) is str and qualname,
        "SEMANTIC_VALIDATOR_IDENTITY",
    )
    return {
        "module": module,
        "qualname": qualname,
        "source_digest": raw_digest(raw),
        "code_digest": raw_digest(code_bytes),
    }
