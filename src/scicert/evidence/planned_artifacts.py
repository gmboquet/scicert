"""Canonical, original-byte inventories for planned release directories."""
from __future__ import annotations

import os
from pathlib import Path, PurePosixPath
import re
import stat
from typing import Any

from ..core.budget import Limits
from ..core.codec import canonical, decode, raw_digest
from ..core.errors import VerificationError, require
from ..core.proof_environment import file_hash
from .shared_identity import TERMINAL_OUTPUT_PATHS

DIRECTORY_FORMAT = "scicert-planned-output-directory/1"
MANIFEST_NAME = ".scicert-output-manifest.json"
MAX_ENTRIES = 16_384
MAX_DIRECTORY_BYTES = 1024 ** 3
MANIFEST_LIMITS = Limits(bytes=4 * 1024 * 1024, depth=6, nodes=150_000, string_chars=1024)
_DIGEST = re.compile(r"sha256:[0-9a-f]{64}")
_FILE_IDENTITY = ("st_dev", "st_ino", "st_mode", "st_size", "st_mtime_ns", "st_ctime_ns")


def canonical_path(name: Any) -> bool:
    if type(name) is not str or not 0 < len(name) <= 1024 or not name.isascii():
        return False
    path = PurePosixPath(name)
    return (name.isprintable() and bool(path.parts) and not path.is_absolute()
            and ".." not in path.parts and str(path) == name and "\\" not in name)


def is_linked_terminal_output(
    root: Path, metadata: os.stat_result, terminal_outputs: set[str] | frozenset[str],
) -> bool:
    """Identify a distinct pathname for the same regular terminal file."""
    if metadata.st_nlink < 2:
        return False
    identity = (metadata.st_dev, metadata.st_ino)
    for terminal_name in terminal_outputs:
        try:
            terminal = (root / terminal_name).lstat()
        except (FileNotFoundError, NotADirectoryError):
            continue
        if stat.S_ISREG(terminal.st_mode) and (terminal.st_dev, terminal.st_ino) == identity:
            return True
    return False


def _directory_path(root: Path, name: str) -> Path:
    require(type(name) is str and name.endswith("/") and canonical_path(name[:-1]),
            "DIRECTORY_OUTPUT_PATH")
    path = root.resolve(strict=True)
    for part in PurePosixPath(name[:-1]).parts:
        path /= part
        try:
            mode = path.lstat().st_mode
        except FileNotFoundError as error:
            raise VerificationError("DIRECTORY_OUTPUT_MISSING", name) from error
        require(stat.S_ISDIR(mode), "DIRECTORY_OUTPUT_PATH", name)
    return path


def directory_manifest_members(raw: bytes, name: str) -> dict[str, dict[str, Any]]:
    """Decode the logical directory artifact for a reader or release closure."""
    require(type(name) is str and name.endswith("/") and canonical_path(name[:-1]),
            "DIRECTORY_OUTPUT_PATH")
    value = decode(raw, MANIFEST_LIMITS)
    require(type(value) is dict and set(value) == {"format", "directory", "members"}
            and value["format"] == DIRECTORY_FORMAT and value["directory"] == name
            and raw == canonical(value, MANIFEST_LIMITS), "DIRECTORY_OUTPUT_MANIFEST", name)
    members = value["members"]
    require(type(members) is dict and 0 < len(members) <= MAX_ENTRIES,
            "DIRECTORY_OUTPUT_MEMBERS", name)
    total = 0
    for member, record in members.items():
        require(canonical_path(member) and member != MANIFEST_NAME and name + member not in TERMINAL_OUTPUT_PATHS,
                "DIRECTORY_OUTPUT_MEMBER_PATH", member)
        require(type(record) is dict and set(record) == {"bytes", "sha256"}
                and type(record["bytes"]) is int and record["bytes"] >= 0
                and type(record["sha256"]) is str and _DIGEST.fullmatch(record["sha256"]),
                "DIRECTORY_OUTPUT_MEMBER", member)
        total += record["bytes"]
        require(total <= MAX_DIRECTORY_BYTES, "DIRECTORY_OUTPUT_LIMIT", name)
    return members


def _inventory(root: Path, directory: Path, name: str, terminal_outputs: set[str] | frozenset[str],
               expected=None) -> dict[str, dict[str, Any]]:
    members = {}
    pending = [directory]
    entries = total = 0
    while pending:
        with os.scandir(pending.pop()) as children:
            for child in children:
                entries += 1
                require(entries <= MAX_ENTRIES, "DIRECTORY_OUTPUT_LIMIT", name)
                path = Path(child.path)
                relative = path.relative_to(directory).as_posix()
                if relative == MANIFEST_NAME or name + relative in terminal_outputs:
                    continue
                require(canonical_path(relative), "DIRECTORY_OUTPUT_MEMBER_PATH", relative)
                metadata = child.stat(follow_symlinks=False)
                if stat.S_ISDIR(metadata.st_mode):
                    pending.append(path)
                    continue
                require(stat.S_ISREG(metadata.st_mode), "DIRECTORY_OUTPUT_MEMBER_TYPE", relative)
                require(not is_linked_terminal_output(root, metadata, terminal_outputs),
                        "DIRECTORY_OUTPUT_MEMBER_PATH", relative)
                size = metadata.st_size
                if expected is not None:
                    require(relative in expected, "DIRECTORY_OUTPUT_UNLISTED_MEMBER", relative)
                    require(size == expected[relative]["bytes"], "DIRECTORY_OUTPUT_CHANGED_MEMBER", relative)
                total += size
                require(total <= MAX_DIRECTORY_BYTES, "DIRECTORY_OUTPUT_LIMIT", name)
                pin = file_hash(path)
                current = path.lstat()
                require(all(getattr(current, field) == getattr(metadata, field) for field in _FILE_IDENTITY),
                        "DIRECTORY_OUTPUT_CHANGED_MEMBER", relative)
                if expected is not None:
                    require(pin == expected[relative]["sha256"], "DIRECTORY_OUTPUT_CHANGED_MEMBER", relative)
                members[relative] = {"bytes": size, "sha256": pin}
    if expected is not None:
        require(members.keys() == expected.keys(), "DIRECTORY_OUTPUT_MISSING_MEMBER", name)
    else:
        require(bool(members), "DIRECTORY_OUTPUT_MEMBERS", name)
    return members


def build_output_directory_manifest(root: Path, name: str) -> bytes:
    """Serialize the nonempty planned output as canonical manifest bytes."""
    directory = _directory_path(root, name)
    return canonical({"format": DIRECTORY_FORMAT, "directory": name,
                      "members": _inventory(root, directory, name, TERMINAL_OUTPUT_PATHS)}, MANIFEST_LIMITS)


def read_output_directory_manifest(root: Path, name: str, expected_sha256: str,
                                   *, byte_limit: int | None = None,
                                   terminal_outputs: set[str] | frozenset[str] = TERMINAL_OUTPUT_PATHS) -> bytes:
    """Verify the pinned manifest and all original files in the directory."""
    directory = _directory_path(root, name)
    manifest = directory / MANIFEST_NAME
    try:
        metadata = manifest.lstat()
    except FileNotFoundError as error:
        raise VerificationError("DIRECTORY_OUTPUT_MANIFEST_MISSING", name) from error
    require(stat.S_ISREG(metadata.st_mode), "DIRECTORY_OUTPUT_MANIFEST", name)
    cap = MANIFEST_LIMITS.bytes if byte_limit is None else min(byte_limit, MANIFEST_LIMITS.bytes)
    with manifest.open("rb") as stream:
        require(not is_linked_terminal_output(root, os.fstat(stream.fileno()), terminal_outputs),
                "DIRECTORY_OUTPUT_MANIFEST", name)
        raw = stream.read(cap + 1)
    require(len(raw) <= cap, "DIRECTORY_OUTPUT_LIMIT", name)
    require(raw_digest(raw) == expected_sha256, "DIRECTORY_OUTPUT_STALE", name)
    _inventory(root, directory, name, terminal_outputs, directory_manifest_members(raw, name))
    return raw
