"""A pinned, isolated stdin/stdout adapter for prepared original byte groups."""

from contextlib import contextmanager
from dataclasses import dataclass
from hashlib import sha256
import os
from pathlib import Path, PurePosixPath
import re
from selectors import DefaultSelector, EVENT_READ
from stat import S_IMODE
from subprocess import DEVNULL, PIPE, Popen, TimeoutExpired
import sys
from tempfile import TemporaryDirectory, TemporaryFile
from time import monotonic

from scicert.campaign.scientific_provenance import is_pin
from scicert.core.budget import Limits
from scicert.core.codec import canonical, decode, digest, raw_digest
from scicert.core.errors import VerificationError, require

from .compiler import MAX_WIRE_BYTES, canonical as artifact_bytes, decode_json

INSTALLATION = "scicert-prepared-raw-transform-installation/1"
REQUEST = "scicert-prepared-raw-transform-request/1"
_CODE = "SCI_RSI_PREPARED_RAW_TRANSFORM"
_NAME = re.compile(r"[A-Za-z][A-Za-z0-9_.-]{0,127}\Z")
_GROUP = {"implementation", "procedure", "parameters", "inputs", "max_output_bytes"}
_FILE = {"path", "sha256", "size", "mode"}
_MANIFEST = {"format", "platform", "launcher", "entry", "script", "files", "procedures"}
_MAX_FILES = 16_384
_MAX_INSTALL_BYTES = 4 * 1024**3
_CHUNK = 1024 * 1024
_ENV = {"LC_ALL": "C", "TZ": "UTC", "PYTHONDONTWRITEBYTECODE": "1", "PYTHONNOUSERSITE": "1",
        "PYTHONSAFEPATH": "1"}


def _name(value):
    return type(value) is str and _NAME.fullmatch(value) is not None


def _relative(value):
    if type(value) is not str or not value or len(value) > 1024 or "\\" in value:
        return False
    path = PurePosixPath(value)
    return not path.is_absolute() and all(part != ".." for part in path.parts) and str(path) == value and value != "."


def check_groups(groups, originals):
    """Validate the exact ordered input roles, byte widths and worker output bounds."""
    require(type(groups) is dict and bool(groups), _CODE + "_GROUPS")
    for name, group in groups.items():
        require(_name(name) and type(group) is dict and group.keys() == _GROUP
                and is_pin(group["implementation"]) and is_pin(group["procedure"])
                and type(group["parameters"]) is dict and type(group["inputs"]) is list and bool(group["inputs"])
                and type(group["max_output_bytes"]) is int and 0 < group["max_output_bytes"] <= MAX_WIRE_BYTES,
                _CODE + "_GROUP", name)
        roles, used = set(), set()
        for row in group["inputs"]:
            require(type(row) is dict and row.keys() == {"name", "original", "size"}
                    and _name(row["name"]) and row["name"] not in roles
                    and is_pin(row["original"]) and row["original"] in originals and row["original"] not in used
                    and type(row["size"]) is int and row["size"] == originals[row["original"]]["size"],
                    _CODE + "_GROUP_INPUT", name)
            roles.add(row["name"])
            used.add(row["original"])


@dataclass(frozen=True)
class DecoderInstallation:
    """Host-selected installed bundle and sandbox launcher. Cases supply their digest only."""

    root: Path
    manifest: bytes
    launcher: Path

    @property
    def identity(self):
        return raw_digest(self.manifest)


def _manifest(installation):
    require(type(installation) is DecoderInstallation and isinstance(installation.root, Path)
            and isinstance(installation.launcher, Path) and type(installation.manifest) is bytes,
            _CODE + "_INSTALLATION")
    raw = installation.manifest
    body = decode(raw, Limits(bytes=8 * 1024 * 1024))
    require(type(body) is dict and body.keys() == _MANIFEST and canonical(body) == raw and body["format"] == INSTALLATION
            and body["platform"] in ("darwin", "linux") and body["platform"] == sys.platform
            and is_pin(body["launcher"]) and _relative(body["entry"]) and (body["script"] is None or _relative(body["script"]))
            and type(body["files"]) is list and 0 < len(body["files"]) <= _MAX_FILES
            and type(body["procedures"]) is list and bool(body["procedures"]) and all(map(is_pin, body["procedures"]))
            and body["procedures"] == sorted(set(body["procedures"])), _CODE + "_INSTALLATION")
    paths = {}
    for row in body["files"]:
        require(type(row) is dict and row.keys() == _FILE and _relative(row["path"]) and row["path"] not in paths
                and is_pin(row["sha256"]) and type(row["size"]) is int and 0 <= row["size"] <= _MAX_INSTALL_BYTES
                and type(row["mode"]) is int and row["mode"] in (0o644, 0o755), _CODE + "_INSTALLATION_FILE")
        paths[row["path"]] = row
    require(list(paths) == sorted(paths) and body["entry"] in paths and paths[body["entry"]]["mode"] == 0o755
            and (body["script"] is None or body["script"] in paths)
            and sum(row["size"] for row in paths.values()) <= _MAX_INSTALL_BYTES, _CODE + "_INSTALLATION_ROSTER")
    return body, paths


def decoder_plan(freeze, decoders):
    """Resolve only host-registered implementations named in the admitted freeze."""
    groups = freeze.get("raw_transforms")
    if groups is None:
        return {}, frozenset()
    require(type(decoders) is dict, _CODE + "_HOST_REGISTRY")
    approved, pins = {}, set()
    for group in groups.values():
        implementation = group["implementation"]
        if implementation not in approved:
            installed = decoders.get(implementation)
            manifest, paths = _manifest(installed)
            require(installed.identity == implementation, _CODE + "_IMPLEMENTATION")
            approved[implementation] = installed, manifest, paths
            pins.update({implementation, manifest["launcher"], *(row["sha256"] for row in paths.values())})
        require(group["procedure"] in approved[implementation][1]["procedures"], _CODE + "_PROCEDURE")
        pins.add(group["procedure"])
    return approved, frozenset(pins)


def _file_pin(path, *, target=None, maximum, budget):
    count, checksum = 0, sha256()
    with path.open("rb") as source:
        while chunk := source.read(_CHUNK):
            budget.tick()
            count += len(chunk)
            require(count <= maximum, _CODE + "_INSTALLATION_FILE", str(path))
            checksum.update(chunk)
            if target is not None:
                target.write(chunk)
    return "sha256:" + checksum.hexdigest(), count


@contextmanager
def _snapshot(selection, budget):
    installation, manifest, paths = selection
    root = installation.root.resolve(strict=True)
    launcher = installation.launcher.resolve(strict=True)
    require(root.is_dir() and launcher.is_file() and not launcher.is_relative_to(root), _CODE + "_INSTALLATION_ROOT")
    require(manifest["platform"] != "darwin" or launcher == Path("/usr/bin/sandbox-exec"), _CODE + "_LAUNCHER")
    executable, _ = _file_pin(launcher, maximum=32 * 1024**2, budget=budget)
    require(executable == manifest["launcher"], _CODE + "_LAUNCHER")
    with TemporaryDirectory(prefix="scicert-decoder-") as temporary:
        snapshot = Path(temporary).resolve()
        require(not snapshot.is_relative_to(root), _CODE + "_INSTALLATION_ROOT")
        for name, row in paths.items():
            source = root / name
            require(source.resolve(strict=True) == source and source.is_file()
                    and S_IMODE(source.stat().st_mode) == row["mode"], _CODE + "_INSTALLATION_FILE", name)
            target = snapshot / name
            target.parent.mkdir(parents=True, exist_ok=True)
            with target.open("xb") as stream:
                actual = _file_pin(source, target=stream, maximum=row["size"], budget=budget)
            require(actual == (row["sha256"], row["size"]), _CODE + "_INSTALLATION_CHANGED", name)
            target.chmod(row["mode"])
        yield launcher, snapshot, manifest
        executable, _ = _file_pin(launcher, maximum=32 * 1024**2, budget=budget)
        require(executable == manifest["launcher"], _CODE + "_LAUNCHER_CHANGED")


def _launch(launcher, root, manifest):
    argv = [manifest["entry"], *([manifest["script"]] if manifest["script"] is not None else [])]
    if manifest["platform"] == "linux":
        return [str(launcher), "--unshare-all", "--disable-userns", "--die-with-parent", "--new-session",
                "--cap-drop", "ALL", "--ro-bind", str(root), "/decoder", "--remount-ro", "/",
                "--chdir", "/decoder", "--", *("/decoder/" + path for path in argv)]
    # Only frozen package bytes and system runtime libraries are reachable on macOS.
    def quoted(path):
        return '"' + str(path).replace("\\", "\\\\").replace('"', '\\"') + '"'

    profile = ('(version 1)(deny default)(allow process-exec (literal ' + quoted(root / argv[0]) + '))'
               '(allow file-read* (subpath ' + quoted(root) + ')(subpath "/System/Library")(subpath "/usr/lib"))'
               '(allow file-read-metadata (literal "/")(literal ' + quoted(root.parent) + '))')
    return [str(launcher), "-p", profile, *(str(root / path) for path in argv)]


def _bounded_response(command, root, request, maximum, budget):
    result = bytearray()
    end = monotonic() + Limits().seconds
    try:
        process = Popen(command, cwd=root, env=_ENV, stdin=request, stdout=PIPE, stderr=DEVNULL, close_fds=True)
    except OSError as error:
        raise VerificationError(_CODE + "_LAUNCH_FAILED") from error
    try:
        with DefaultSelector() as selector:
            selector.register(process.stdout, EVENT_READ)
            while True:
                budget.tick()
                remaining = end - monotonic()
                budget_left = budget.remaining_seconds()
                if budget_left is not None:
                    remaining = min(remaining, budget_left)
                require(remaining > 0 and selector.select(remaining), "TIME_LIMIT", "Prepared raw decoder timeout")
                chunk = os.read(process.stdout.fileno(), min(_CHUNK, maximum + 1 - len(result)))
                if not chunk:
                    break
                result.extend(chunk)
                require(len(result) <= maximum, "BYTE_LIMIT", "Prepared raw decoder output")
        require(process.wait(timeout=max(0, end - monotonic())) == 0, _CODE + "_DECODER_FAILED")
    except TimeoutExpired as error:
        raise VerificationError("TIME_LIMIT", "Prepared raw decoder did not exit") from error
    finally:
        process.stdout.close()
        if process.poll() is None:
            process.kill()
            process.wait()
    return bytes(result)


def run_groups(freeze, selection, raw_inputs, budget):
    """Execute selected decoders with only their group's already authenticated original bytes."""
    groups = freeze.get("raw_transforms", {})
    documents, rows = {}, []
    for implementation, installation in selection.items():
        with _snapshot(installation, budget) as (launcher, root, manifest):
            command = _launch(launcher, root, manifest)
            for name, group in groups.items():
                if group["implementation"] != implementation:
                    continue
                header = {"format": REQUEST, "procedure": group["procedure"], "parameters": group["parameters"],
                          "inputs": group["inputs"]}
                with TemporaryFile("w+b") as request:
                    request.write(canonical(header) + b"\n")
                    for row in group["inputs"]:
                        raw = raw_inputs[row["original"]]
                        require(type(raw) is bytes and len(raw) == row["size"] and raw_digest(raw) == row["original"],
                                _CODE + "_ORIGINAL", row["name"])
                        request.write(raw)
                    request.seek(0)
                    output = _bounded_response(command, root, request, group["max_output_bytes"], budget)
                document = decode_json(output)
                require(artifact_bytes(document) == output, _CODE + "_CANONICAL_OUTPUT", name)
                documents[name] = document
                rows.append({"group": name, "implementation": implementation, "procedure": group["procedure"],
                             "request": digest(header), "output": raw_digest(output), "output_bytes": len(output)})
    require(documents.keys() == groups.keys(), _CODE + "_GROUP_ROSTER")
    return documents, sorted(rows, key=lambda row: row["group"])
