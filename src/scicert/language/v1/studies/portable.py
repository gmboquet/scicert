"""Carry original data with a SciCert study. Embedded inputs never fall back to files."""
import base64
import re
import zlib

from scicert.core.codec import raw_digest
from ..ast import LanguageError
from ..physical_source import _text
from .balance import require
from .experiment import fields

NAME = "embedded_assets"
SOURCE_LIMIT = 1_000_000
ASSET_LIMIT = 2_000_000
TOTAL_LIMIT = 8_000_000
COUNT_LIMIT = 64


def valid_path(name):
    # Portable paths use only ordinary names below the study's directory.
    return (isinstance(name, str) and len(name) <= 300 and len(name.split("/")) <= 8
            and all(re.fullmatch(r"[A-Za-z0-9][A-Za-z0-9_.-]{0,95}", p) and not p.endswith(".")
                    for p in name.split("/"))
            and name.rpartition(".")[2] in {
                "json", "csv", "obj", "stl", "step", "stp", "iges", "igs", "sci", "pdf", "txt"
            })


def _decode(parts, maximum, block):
    require(parts.kind == "array" and 1 <= len(parts["items"]) <= 244,
            "Expected a bounded list of compressed data chunks", parts)
    try:
        encoded = "".join(_text(item) for item in parts["items"])
        data = base64.b64decode(encoded, validate=True)
        decoder = zlib.decompressobj()
        content = decoder.decompress(data, maximum + 1)
    except (ValueError, zlib.error) as exc:
        raise LanguageError("STUDY_ASSET", "Invalid encoded study data", block.span) from exc
    if (len(content) > maximum or not decoder.eof or decoder.unused_data or decoder.unconsumed_tail):
        raise LanguageError("STUDY_ASSET", "Truncated, oversized or trailing study data", block.span)
    return content


def unpack(module):
    from . import _source

    found = [d for d in module.declarations if d.kind == "scientific"
             and d["category"] == "dataset" and d["name"] == NAME]
    if not found:
        return module, None
    data = found[0]
    require(len(found) == 1 and data is module.declarations[-1],
            "Embedded data must appear once at the end of the study", data)
    meta = fields(data, "encoding entries")
    require(_text(meta["encoding"]) == "zlib-base64/v1", "Unknown data encoding", data)
    entries = meta["entries"]
    require(entries.kind == "array" and 1 <= len(entries["items"]) <= COUNT_LIMIT,
            "Use 1 to 64 distinct original data files", entries)
    assets, remaining = {}, TOTAL_LIMIT
    for entry in entries["items"]:
        spec = fields(entry, "path sha256 chunks")
        name = _text(spec["path"])
        require(valid_path(name) and name not in assets, "Unsafe or repeated asset name", entry)
        raw = _decode(spec["chunks"], min(ASSET_LIMIT, remaining), entry)
        if raw_digest(raw) != _text(spec["sha256"]):
            raise LanguageError("STUDY_ASSET", f"Original bytes changed for {name}", entry.span)
        assets[name] = raw
        remaining -= len(raw)
    return _source(module.source[:data.span.start]), assets


def package(source, assets):
    """Serialize bytes in a terminal dataset. The normal parser checks the resulting source."""
    if not assets:
        return source
    rows = []
    for name, raw in sorted(assets.items()):
        require(valid_path(name), "Cannot pack this asset path")
        text = base64.b64encode(zlib.compress(raw, level=9)).decode("ascii")
        parts = ",\n            ".join('"' + text[i:i + 4096] + '"' for i in range(0, len(text), 4096))
        rows.append(f'        {{path: "{name}", sha256: "{raw_digest(raw)}", chunks: [\n            {parts}]}}')
    body = (f'dataset {NAME} {{\n    encoding = "zlib-base64/v1";\n    entries = [\n'
            + ",\n".join(rows) + "\n    ];\n}\n")
    bundled = source + (b"" if source.endswith(b"\n") else b"\n") + body.encode()
    if len(bundled) > SOURCE_LIMIT:
        raise LanguageError("STUDY_SOURCE", "Packed study exceeds 1 MB. Use the original named inputs.")
    return bundled
