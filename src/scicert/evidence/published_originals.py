"""Read an exact manifest and content-addressed originals within one publication directory."""

from collections.abc import Mapping
from contextlib import ExitStack, contextmanager
import os
from pathlib import Path
import stat

from ..core.codec import raw_digest
from ..core.errors import VerificationError, require
from ..language.v1.cli import write_bytes_new
from .original_measurement import _measure
from .workload_measurement import _digest


_FILE_IDENTITY = ("st_dev", "st_ino", "st_mode", "st_nlink", "st_size", "st_mtime_ns", "st_ctime_ns")


def _file_identity(metadata):
    return tuple(getattr(metadata, name) for name in _FILE_IDENTITY)


def _directory_entries(directory, expected, code):
    captured = {}
    descriptor = os.open(".", os.O_RDONLY | os.O_NOFOLLOW | os.O_DIRECTORY, dir_fd=directory)
    try:
        with os.scandir(descriptor) as entries:
            for entry in entries:
                require(entry.name in expected, code + "_CONTENTS", entry.name)
                captured[entry.name] = entry.stat(follow_symlinks=False)
    finally:
        os.close(descriptor)
    require(captured.keys() == expected, code + "_CONTENTS")
    return captured


def _require_same_entries(directory, previous, code):
    current = _directory_entries(directory, previous.keys(), code)
    require(all(_file_identity(current[name]) == _file_identity(old) for name, old in previous.items()),
            code + "_CONTENTS")


def _regular_original(metadata, name, code):
    require(stat.S_ISREG(metadata.st_mode) and metadata.st_nlink == 1, code + "_FILE_PATH", name)


@contextmanager
def _open_original(directory, name, metadata, code):
    """Hold the expected inode during verification, refusing symlinks and aliases."""
    _regular_original(metadata, name, code)
    expected = _file_identity(metadata)
    try:
        descriptor = os.open(name, os.O_RDONLY | os.O_NOFOLLOW | os.O_NONBLOCK, dir_fd=directory)
    except OSError as error:
        raise VerificationError(code + "_FILE_PATH", name) from error
    with os.fdopen(descriptor, "rb") as stream:
        require(_file_identity(os.fstat(stream.fileno())) == expected, code + "_FILE_PATH", name)
        yield stream
        require(_file_identity(os.fstat(stream.fileno())) == expected, code + "_FILE_PATH", name)


def _object_name(pin):
    return pin.removeprefix("sha256:")


def write_publication(output, manifest_name, manifest, originals, files):
    """Complete a new local package by writing its manifest after the objects."""
    output = Path(output)
    output.mkdir(mode=0o700, parents=True, exist_ok=False)
    objects = output / "objects"
    written = []
    try:
        objects.mkdir()
        for digest, entry in files.items():
            path = output / entry["path"]
            with path.open("xb") as stream:
                written.append(path)
                stream.write(originals[digest])
                stream.flush()
                os.fsync(stream.fileno())
        write_bytes_new(output / manifest_name, manifest)
    except BaseException:
        (output / manifest_name).unlink(missing_ok=True)
        for path in reversed(written):
            path.unlink(missing_ok=True)
        if objects.exists():
            objects.rmdir()
        output.rmdir()
        raise


def validate_file_inventory(files, *, max_files, max_file_bytes, total_limit, diagnostic_prefix, allow_empty=False):
    """Validate the exact object path, digest and byte count of each declared file."""
    code = diagnostic_prefix
    require(type(files) is dict and 0 < len(files) <= max_files, code + "_FILES")
    total = 0
    for pin, entry in files.items():
        require(_digest(pin) and type(entry) is dict and entry.keys() == {"path", "sha256", "bytes"}
                and entry["sha256"] == pin, code + "_FILES")
        require(entry["path"] == "objects/" + _object_name(pin), code + "_FILE_PATH", pin)
        size = entry["bytes"]
        require(type(size) is int and 0 <= size <= max_file_bytes
                and (size > 0 or (allow_empty and pin == raw_digest(b""))), code + "_FILE_SIZE", pin)
        total += size
        require(total <= total_limit, code + "_FILES")


@contextmanager
def open_publication(path, manifest_name, *, manifest_limit, diagnostic_prefix):
    """Read the manifest and hold the package and objects directories until the verifier returns."""
    code = diagnostic_prefix
    path = Path(path)
    require(path.name == manifest_name and os.open in os.supports_dir_fd and os.scandir in os.supports_fd
            and hasattr(os, "O_NOFOLLOW") and hasattr(os, "O_DIRECTORY"), code + "_MANIFEST_PATH")
    flags = os.O_RDONLY | os.O_NOFOLLOW | os.O_DIRECTORY
    with ExitStack() as resources:
        try:
            directory = os.open(path.parent, flags)
            resources.callback(os.close, directory)
            objects = os.open("objects", flags, dir_fd=directory)
            resources.callback(os.close, objects)
        except OSError as error:
            raise VerificationError(code + "_CONTENTS") from error
        parent = os.fstat(directory)
        root = _directory_entries(directory, {manifest_name, "objects"}, code)
        require(_file_identity(root["objects"]) == _file_identity(os.fstat(objects)), code + "_CONTENTS")
        metadata = root[manifest_name]
        with _open_original(directory, manifest_name, metadata, code) as stream:
            require(0 < metadata.st_size <= manifest_limit, code + "_MANIFEST")
            raw = stream.read(metadata.st_size + 1)
        yield raw, objects
        _require_same_entries(directory, root, code)
        require(_file_identity(os.stat(path.parent, follow_symlinks=False)) == _file_identity(parent), code + "_CONTENTS")


class PublishedOriginals(Mapping):
    """Read identified metadata on demand and stream remaining declared files."""

    def __init__(self, directory, files, *, max_file_bytes, diagnostic_prefix):
        self.directory = directory
        self.files = files
        self.max_file_bytes = max_file_bytes
        self.code = diagnostic_prefix
        self.metadata = _directory_entries(directory, {_object_name(pin) for pin in files}, self.code)
        self._cached = {}
        for pin, entry in files.items():
            name = _object_name(pin)
            metadata = self.metadata[name]
            _regular_original(metadata, name, self.code)
            require(metadata.st_size == entry["bytes"], self.code + "_FILE_SIZE", name)

    def read(self, pin, *, limit=None):
        require(_digest(pin) and pin in self.files, self.code + "_ORIGINAL_SCOPE")
        limit = self.max_file_bytes if limit is None else min(limit, self.max_file_bytes)
        size = self.files[pin]["bytes"]
        require(size <= limit, self.code + "_FILE_SIZE", pin)
        if pin not in self._cached:
            name = _object_name(pin)
            with _open_original(self.directory, name, self.metadata[name], self.code) as stream:
                raw = stream.read(size + 1)
            require(len(raw) == size, self.code + "_FILE_SIZE", name)
            require(raw_digest(raw) == pin, self.code + "_FILE_DIGEST", name)
            self._cached[pin] = raw
        return self._cached[pin]

    def __getitem__(self, pin):
        return self.read(pin)

    def __contains__(self, pin):
        return pin in self.files

    def __iter__(self):
        return iter(self.files)

    def __len__(self):
        return len(self.files)

    def verify_remaining(self):
        for pin in sorted(self.files.keys() - self._cached.keys()):
            name = _object_name(pin)
            length = self.files[pin]["bytes"]
            with _open_original(self.directory, name, self.metadata[name], self.code) as stream:
                actual, size = _measure(stream, length, self.code + "_FILE_SIZE")
            require(size == length, self.code + "_FILE_SIZE", name)
            require(actual == pin, self.code + "_FILE_DIGEST", name)
        _require_same_entries(self.directory, self.metadata, self.code)
