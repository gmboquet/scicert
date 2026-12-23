"""Inspect an isolated general installation against its original wheel."""
from email.parser import BytesParser
from importlib.machinery import SourceFileLoader
from io import BytesIO
import os
from pathlib import Path, PurePosixPath
import re
import stat
import sys
import sysconfig
import zipfile
import zlib

from .core.budget import Limits
from .core.codec import decode, digest, raw_digest
from .core.errors import VerificationError, require


PACKAGE_ROOTS = ("scicert/",)
APPROVAL_LIMITS = Limits(bytes=65_536, depth=16, nodes=4096)
INVENTORY_LIMITS = Limits(bytes=2_097_152, depth=16, nodes=25_000)
SOURCE_SUFFIXES = (".py", ".json", ".ebnf", ".lean", ".sci")
MAX_MEMBERS = 4096
MAX_EXPANDED_BYTES = 134_217_728
_PIN = re.compile(r"sha256:[0-9a-f]{64}")


def _fields(value, fields, code):
    require(type(value) is dict and set(value) == fields, code)
    return value


def _pin(value, code):
    require(type(value) is str and _PIN.fullmatch(value), code)
    return value


def _member_path(value):
    path = PurePosixPath(value)
    return (bool(value) and not path.is_absolute() and ".." not in path.parts
            and path.as_posix() == value and "\\" not in value
            and all(32 < ord(character) <= 126 for character in value))


def wheel_package(raw, budget):
    """Read original wheel payload without extracting it or executing its code."""
    code = "FRESH_INSTALL_WHEEL"
    files, metadata = {}, {}
    registry_bytes = None
    try:
        with zipfile.ZipFile(BytesIO(raw)) as wheel:
            members = wheel.infolist()
            require(0 < len(members) <= MAX_MEMBERS
                    and sum(item.file_size for item in members) <= MAX_EXPANDED_BYTES, code)
            seen = set()
            for item in members:
                budget.tick()
                name = item.filename[:-1] if item.is_dir() else item.filename
                mode = stat.S_IFMT(item.external_attr >> 16)
                inferred = stat.S_IFDIR if item.is_dir() else stat.S_IFREG
                require(item.orig_filename == item.filename and _member_path(name) and name not in seen
                        and mode in {0, inferred} and not item.flag_bits & 1, code)
                seen.add(name)
                if item.is_dir():
                    continue
                if name.startswith(PACKAGE_ROOTS):
                    require("__pycache__" not in PurePosixPath(name).parts
                            and not name.endswith((".pyc", ".pyo", ".so", ".pyd")), code)
                    with wheel.open(item) as stream:
                        data = stream.read(item.file_size + 1)
                    require(len(data) == item.file_size, code)
                    files[name] = raw_digest(data)
                    if name == "scicert/spec/registry.json":
                        registry_bytes = data
                else:
                    directory, separator, relative = name.partition("/")
                    require(separator and relative and directory.startswith("scicert-")
                            and directory.endswith(".dist-info"), code)
                    if relative == "WHEEL":
                        require(item.file_size <= APPROVAL_LIMITS.bytes, code)
                        metadata[directory] = BytesParser().parsebytes(wheel.read(item))
    except (zipfile.BadZipFile, RuntimeError, NotImplementedError, ValueError, OSError, zlib.error) as error:
        raise VerificationError(code) from error
    require(len(metadata) == 1 and next(iter(metadata.values())).get_all("Root-Is-Purelib") == ["true"]
            and "scicert/__init__.py" in files and registry_bytes is not None, code)
    registry = decode(registry_bytes, INVENTORY_LIMITS)
    require(type(registry) is dict and type(registry.get("components")) is dict and registry["components"]
            and all(files.get("scicert/spec/" + name) == _pin(pin, code)
                    for name, pin in registry["components"].items()), "FRESH_INSTALL_WHEEL_REGISTRY")
    build = digest({name.removeprefix("scicert/"): pin for name, pin in files.items()
                    if name.startswith("scicert/") and name.endswith(SOURCE_SUFFIXES)})
    return files, build, digest(registry)


def _installed_root():
    require(sys.flags.isolated and sys.dont_write_bytecode and sys.pycache_prefix is None,
            "FRESH_OBSERVATION_ISOLATED_PYTHON")
    prefix = Path(sys.prefix).resolve(strict=True)
    purelib = Path(sysconfig.get_path("purelib")).resolve(strict=True)
    require(prefix != Path(sys.base_prefix).resolve(strict=True) and purelib.is_relative_to(prefix),
            "FRESH_OBSERVATION_VIRTUAL_ENVIRONMENT")
    return purelib


def _hash_file(path, remaining):
    require(not path.is_symlink() and path.is_file(), "FRESH_OBSERVATION_INSTALL_FILE")
    size = path.stat().st_size
    require(size <= remaining, "FRESH_OBSERVATION_INSTALL_BYTES")
    with path.open("rb") as stream:
        raw = stream.read(size + 1)
    require(len(raw) == size, "FRESH_OBSERVATION_INSTALL_CHANGED")
    return raw_digest(raw), size


def _installed_files(root, expected, budget):
    pending = [root / package for package in PACKAGE_ROOTS if any(path.startswith(package) for path in expected)]
    require(all(path.resolve(strict=True) == path for path in pending), "FRESH_OBSERVATION_INSTALL_TREE")
    files, remaining, entries = {}, MAX_EXPANDED_BYTES, 0
    while pending:
        path = pending.pop()
        budget.tick()
        entries += 1
        require(entries <= 2 * MAX_MEMBERS and not path.is_symlink(), "FRESH_OBSERVATION_INSTALL_TREE")
        if path.is_dir():
            require(path.name != "__pycache__", "FRESH_OBSERVATION_BYTECODE_CACHE")
            with os.scandir(path) as children:
                for child in children:
                    require(len(pending) + entries < 2 * MAX_MEMBERS, "FRESH_OBSERVATION_INSTALL_TREE")
                    pending.append(Path(child.path))
            continue
        relative = path.relative_to(root).as_posix()
        require(relative in expected, "FRESH_OBSERVATION_UNEXPECTED_INSTALL_FILE")
        files[relative], size = _hash_file(path, remaining)
        remaining -= size
    require(files == expected, "FRESH_OBSERVATION_WHEEL_MISMATCH")
    return files


def _loaded_project_imports(root, files, modules):
    origins = {}
    for name, module in tuple(modules.items()):
        spec = getattr(module, "__spec__", None)
        if name == "__main__" and spec is not None:
            name = spec.name
        require(name != "tests" and not name.startswith(("tests.", "scicert.tests.")),
                "FRESH_OBSERVATION_TEST_IMPORT")
        if not (name in {"scicert"}
                or name.startswith("scicert.")):
            continue
        code = "FRESH_OBSERVATION_IMPORT_ORIGIN"
        location = getattr(module, "__file__", None)
        require(type(location) is str and spec is not None and spec.name == name
                and spec.origin == location and isinstance(spec.loader, SourceFileLoader), code)
        path = Path(location)
        require(path.is_absolute() and path.is_relative_to(root)
                and path.resolve(strict=True) == path, code)
        relative = path.relative_to(root).as_posix()
        module_path = name.replace(".", "/")
        require(relative in files and relative in (module_path + ".py", module_path + "/__init__.py"), code)
        pin, _ = _hash_file(path, MAX_EXPANDED_BYTES)
        require(pin == files[relative], code)
        origins[name] = {"module": name, "origin": "INSTALLED_RELEASE", "path": relative, "sha256": pin}
    require("scicert" in origins, "FRESH_OBSERVATION_IMPORT_ORIGIN")
    return origins
