"""Load host-pinned original files and standalone SQLite snapshots."""
from collections.abc import Mapping
from contextlib import ExitStack, contextmanager
import hashlib
import os
from pathlib import Path
import re
import stat

from ..core.budget import Limits
from ..core.codec import raw_digest
from ..core.errors import require


ORIGINAL_LIMIT = Limits().bytes
TOTAL_ORIGINAL_LIMIT = 2 * 1024 * 1024 * 1024
DATABASE_LIMIT = 2 * 1024 * 1024 * 1024
_PIN = re.compile(r"sha256:[0-9a-f]{64}")


class HostOriginals:
    def __init__(self, folder, *, diagnostic_prefix, total_limit=TOTAL_ORIGINAL_LIMIT, unavailable=()):
        self.folder = folder.resolve(strict=True)
        self.remaining = total_limit
        self.diagnostic_prefix = diagnostic_prefix
        self.loaded = {}
        self.unavailable = frozenset(unavailable)

    def _path(self, ref):
        require(type(ref) is dict and set(ref) == {"path", "sha256"} and type(ref["sha256"]) is str
                and _PIN.fullmatch(ref["sha256"]), self.diagnostic_prefix + "_ORIGINAL_REFERENCE")
        require(ref["sha256"] not in self.unavailable, self.diagnostic_prefix + "_RESTRICTED_ORIGINAL")
        name = ref["path"]
        require(type(name) is str and name and not Path(name).is_absolute() and ".." not in Path(name).parts,
                self.diagnostic_prefix + "_ORIGINAL_PATH")
        path = (self.folder / name).resolve(strict=True)
        require(path.is_relative_to(self.folder) and path.is_file(), self.diagnostic_prefix + "_ORIGINAL_PATH")
        return path

    def read(self, ref, *, limit=ORIGINAL_LIMIT):
        path = self._path(ref)
        if path in self.loaded:
            pin, raw = self.loaded[path]
            require(pin == ref["sha256"], self.diagnostic_prefix + "_ORIGINAL_DIGEST", ref["path"])
            require(len(raw) <= limit, self.diagnostic_prefix + "_ORIGINAL_LIMIT")
            return raw
        limit = min(limit, self.remaining)
        with path.open("rb") as stream:
            raw = stream.read(limit + 1)
        require(len(raw) <= limit, self.diagnostic_prefix + "_ORIGINAL_LIMIT")
        require(raw_digest(raw) == ref["sha256"], self.diagnostic_prefix + "_ORIGINAL_DIGEST", ref["path"])
        self.remaining -= len(raw)
        self.loaded[path] = (ref["sha256"], raw)
        return raw

    @contextmanager
    def open_sized_stream(self, ref, *, size):
        """Open a confined original of the selected size for a digest-checking consumer."""
        path = self._path(ref)
        code = self.diagnostic_prefix
        require(type(size) is int and 0 < size < 2**63, code + "_ORIGINAL_LIMIT")
        *parents, name = path.relative_to(self.folder).parts
        flags = os.O_RDONLY | os.O_NOFOLLOW | os.O_CLOEXEC
        with ExitStack() as stack:
            parent = os.open(self.folder, flags | os.O_DIRECTORY)
            stack.callback(os.close, parent)
            for component in parents:
                parent = os.open(component, flags | os.O_DIRECTORY, dir_fd=parent)
                stack.callback(os.close, parent)
            stream = stack.enter_context(os.fdopen(os.open(name, flags | os.O_NONBLOCK, dir_fd=parent), "rb"))
            info = os.fstat(stream.fileno())
            require(stat.S_ISREG(info.st_mode), code + "_ORIGINAL_PATH")
            require(info.st_size == size, code + "_ORIGINAL_LIMIT")
            yield stream

    def material(self, refs, *, limit=ORIGINAL_LIMIT):
        require(type(refs) is dict, self.diagnostic_prefix + "_ORIGINAL_REFERENCE")
        result = {}
        for pin, ref in refs.items():
            require(type(ref) is dict and ref.get("sha256") == pin,
                    self.diagnostic_prefix + "_ORIGINAL_REFERENCE")
            raw = self.read(ref, limit=limit)
            result[pin] = raw
        return result

    def database(self, ref, destination):
        source = self._path(ref)
        companions = [source.with_name(source.name + suffix) for suffix in ("-wal", "-shm", "-journal")]
        require(not any(path.exists() or path.is_symlink() for path in companions), self.diagnostic_prefix + "_SNAPSHOT_REQUIRED")
        digest, length = hashlib.sha256(), 0
        with source.open("rb") as original, destination.open("xb") as copy:
            require(original.read(16) == b"SQLite format 3\x00", self.diagnostic_prefix + "_SNAPSHOT_REQUIRED")
            original.seek(0)
            for chunk in iter(lambda: original.read(1024 * 1024), b""):
                length += len(chunk)
                require(length <= DATABASE_LIMIT, self.diagnostic_prefix + "_SNAPSHOT_LIMIT")
                digest.update(chunk)
                copy.write(chunk)
        require("sha256:" + digest.hexdigest() == ref["sha256"], self.diagnostic_prefix + "_ORIGINAL_DIGEST", ref["path"])
        require(not any(path.exists() or path.is_symlink() for path in companions), self.diagnostic_prefix + "_SNAPSHOT_REQUIRED")
        return destination


class SelectedHostOriginals(Mapping):
    """Resolve a selected digest roster lazily and record the originals opened."""

    def __init__(self, source, references, *, per_file_limit=ORIGINAL_LIMIT):
        self.source = source
        self.references = references
        self.per_file_limit = per_file_limit
        self.opened = {}

    def __getitem__(self, pin):
        raw = self.source.read(self.references[pin], limit=self.per_file_limit)
        self.opened[pin] = len(raw)
        return raw

    def __iter__(self):
        return iter(self.references)

    def __len__(self):
        return len(self.references)


def _file_identity(file_stat):
    return file_stat.st_dev, file_stat.st_ino


class WithheldHostOriginals(Mapping):
    """Load pinned bytes lazily and refuse aliases to known withheld originals."""

    def __init__(self, folder, refs, unavailable, *, withheld_digests, diagnostic_prefix,
                 max_originals, per_file_limit=ORIGINAL_LIMIT, total_limit=TOTAL_ORIGINAL_LIMIT, withheld_paths=()):
        code = diagnostic_prefix
        require(type(refs) is dict and 0 < len(refs) <= max_originals, code + "_ORIGINALS")
        for pin, ref in refs.items():
            require(type(pin) is str and _PIN.fullmatch(pin) and type(ref) is dict and ref.keys() == {"path", "sha256"}
                    and ref["sha256"] == pin, code + "_ORIGINALS")
            name = ref["path"]
            require(type(name) is str and name and "\x00" not in name and not Path(name).is_absolute()
                    and ".." not in Path(name).parts, code + "_ORIGINAL_PATH")
        withheld_paths = tuple(withheld_paths)
        require(len(withheld_paths) <= max_originals
                and all(isinstance(path, Path) and path.is_absolute() for path in withheld_paths), code + "_WITHHELD")
        require(type(withheld_digests) is list and (withheld_digests or withheld_paths)
                and len(withheld_digests) <= max_originals
                and all(type(pin) is str and _PIN.fullmatch(pin) and pin in refs for pin in withheld_digests)
                and len(set(withheld_digests)) == len(withheld_digests), code + "_WITHHELD")
        self._code = code
        self._refs = refs
        self._withheld = frozenset(withheld_digests)
        self._withheld_paths = withheld_paths
        self._unavailable = frozenset(unavailable)
        self._per_file_limit = per_file_limit
        self._remaining = total_limit
        self._cache = {}
        self._reader = HostOriginals(Path(folder), diagnostic_prefix=code)
        self._protected_identities = set()
        self._refresh_held_out()

    def _refresh_held_out(self):
        # Resolve metadata without reading bytes and retain the earlier inode
        # if a selected path subsequently changes.
        for pin in self._withheld:
            try:
                path = self._reader._path(self._refs[pin])
                self._protected_identities.add(_file_identity(path.stat()))
            except FileNotFoundError:
                continue
        for path in self._withheld_paths:
            try:
                self._protected_identities.add(_file_identity(path.stat()))
            except FileNotFoundError:
                continue

    def read(self, pin, *, limit=None):
        """Read an original under the file, aggregate, and caller limits."""
        code = self._code
        limit = self._per_file_limit if limit is None else min(limit, self._per_file_limit)
        ref = self._refs[pin]
        require(pin not in self._unavailable, code + "_RESTRICTED_ORIGINAL")
        if pin in self._cache:
            raw = self._cache[pin]
            require(len(raw) <= limit, code + "_ORIGINAL_LIMIT")
            return raw
        path = self._reader._path(ref)
        protected = pin in self._withheld
        if not protected:
            self._refresh_held_out()
            require(_file_identity(path.stat()) not in self._protected_identities, code + "_WITHHELD_ALIAS")

        # Track the descriptor before reading in case the path changed
        # after the metadata check.
        flags = os.O_RDONLY | getattr(os, "O_NOFOLLOW", 0) | getattr(os, "O_NONBLOCK", 0) | getattr(os, "O_BINARY", 0)
        with os.fdopen(os.open(path, flags), "rb") as stream:
            opened = os.fstat(stream.fileno())
            require(stat.S_ISREG(opened.st_mode), code + "_ORIGINAL_PATH")
            if protected:
                self._protected_identities.add(_file_identity(opened))
            else:
                self._refresh_held_out()
                require(_file_identity(opened) not in self._protected_identities, code + "_WITHHELD_ALIAS")
            size = opened.st_size
            require(0 < size <= min(limit, self._remaining), code + "_ORIGINAL_LIMIT")
            raw = stream.read(size + 1)
        require(len(raw) == size and raw_digest(raw) == pin, code + "_ORIGINAL_DIGEST")
        self._remaining -= size
        self._cache[pin] = raw
        return raw

    def cached_originals(self):
        """Snapshot the successfully read originals without consulting the filesystem."""
        return self._cache.copy()

    def restrict(self, unavailable):
        """Apply further digest restrictions without dropping prior inode checks."""
        self._unavailable |= frozenset(unavailable)

    def read_public_document(self, path, pin, *, limit):
        """Read a separately selected public file under the same withheld inode guard."""
        require(pin not in self._withheld, self._code + "_WITHHELD_ALIAS")
        self._refresh_held_out()
        protected_paths = (*self._withheld_paths,
                           *(self._reader.folder / self._refs[root]["path"] for root in sorted(self._withheld)))
        path = Path(path).resolve(strict=True)
        reader = WithheldHostOriginals(path.parent, {pin: {"path": path.name, "sha256": pin}}, self._unavailable,
                                       withheld_digests=[], withheld_paths=protected_paths, diagnostic_prefix=self._code,
                                       max_originals=max(1, len(protected_paths)), per_file_limit=limit, total_limit=limit)
        reader._protected_identities.update(self._protected_identities)
        return reader.read(pin)

    def __getitem__(self, pin):
        return self.read(pin)

    def __contains__(self, pin):
        return pin in self._refs

    def __iter__(self):
        return iter(self._refs)

    def __len__(self):
        return len(self._refs)


def read_guarded_original(path, pin, *, withheld_paths, limit, diagnostic_prefix):
    """Read one pinned document while refusing aliases to externally selected holdouts."""
    path = Path(path).resolve(strict=True)
    return WithheldHostOriginals(
        path.parent, {pin: {"path": path.name, "sha256": pin}}, (), withheld_digests=[],
        withheld_paths=withheld_paths, diagnostic_prefix=diagnostic_prefix, max_originals=256,
        per_file_limit=limit, total_limit=limit,
    ).read(pin)
