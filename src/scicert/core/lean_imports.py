"""Pinned Lean import parsing and path selection for host-owned proof files."""

import os
from pathlib import Path
import stat
import sys

from .._vendor.geolean.lean_imports import (
    MAX_SOURCE_BYTES as MAX_SOURCE_BYTES,
    MODULE_NAME as MODULE_NAME,
    _clean_lean as _clean_lean,
    re as re,
    source_imports as source_imports,
)
from .errors import VerificationError as VerificationError, require as require


# Only the checkout alias to this actual package may stand in for its
# directory. In particular, never infer a new package from a supplied path.
_PACKAGE = Path(__file__).resolve().parents[1]
_CHECKOUT = _PACKAGE.parent.parent / "scicert" if _PACKAGE.parent.name == "src" else None


def selected_path(path, *, code, directory=False, allow_missing=False):
    """Inspect every existing component before following a proof path.

    Keep the checkout alias and canonical macOS temporary-directory aliases.
    Ordinary '..' in host configuration is interpreted only after checking
    the preceding directory. A link into a sibling tree is never an alias.
    """
    try:
        absolute = Path(path).absolute()
        cursor = Path(absolute.anchor)
        missing = False
        for i, component in enumerate(absolute.parts[1:], 1):
            if component == "..":
                require(not missing, code, "Missing parent of a selected path")
                cursor = cursor.parent
                continue
            cursor /= component
            if missing:
                continue
            try:
                mode = cursor.lstat().st_mode
            except FileNotFoundError:
                if not allow_missing:
                    raise
                missing = True
                continue
            if stat.S_ISLNK(mode):
                target = Path(os.readlink(cursor))
                if cursor == _CHECKOUT and target in (Path("src/scicert"), _PACKAGE):
                    cursor = _PACKAGE
                elif (sys.platform == "darwin" and str(cursor) in ("/tmp", "/var", "/etc")
                      and target in (Path("private") / component, Path("/private") / component)):
                    cursor = Path("/private") / component
                else:
                    raise VerificationError(code, "Linked proof path outside the recognized package aliases")
                require(cursor.resolve(strict=True) == cursor, code, "Redirected proof path alias")
                mode = cursor.lstat().st_mode
            if i < len(absolute.parts) - 1:
                require(stat.S_ISDIR(mode), code, "Expected a directory in the selected proof path")
        if not missing:
            mode = cursor.lstat().st_mode
            require(stat.S_ISDIR(mode) if directory else stat.S_ISREG(mode), code,
                    "Unexpected proof path type")
        return cursor
    except (OSError, RuntimeError, TypeError, ValueError) as error:
        raise VerificationError(code, "Cannot select proof path") from error


def selected_root(path, *, code):
    """Bind a checked directory across a host operation without changing wire identifiers."""
    root = selected_path(path, code=code, directory=True)
    # LEAN_PATH and PATH are lists. One configured root must remain one entry.
    require(os.pathsep not in os.fspath(root), code, "Ambiguous compiler search path")
    try:
        info = root.lstat()
    except OSError as error:
        raise VerificationError(code, "Cannot open selected proof directory") from error
    require(stat.S_ISDIR(info.st_mode), code, "Expected a proof directory")
    return root, info.st_dev, info.st_ino
