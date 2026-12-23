"""Read pinned members from the seekable ZIP subset used for exposed tensors.

The caller admits the original archive and its role separately. No filesystem
paths are opened here. Inspect every header before decoding selected data.
Unselected payloads are never decompressed or certified by this operation.
"""
from __future__ import annotations

from hashlib import sha256
import re
import stat
from struct import Struct
import zlib

from .ast import LanguageError

MAX_ARCHIVE = 16_000_000
MAX_DECODED = 32_000_000
MAX_MEMBERS = 1_024
MAX_DIRECTORY = 512_000
MAX_NAME = 240

# Classic ZIP written in one pass to a seekable stream. No descriptors,
# comments, extra fields, split volumes, executable prefixes or ZIP64.
_END = Struct("<4s4H2IH")
_CENTRAL = Struct("<4s6H3I5H2I")
_LOCAL = Struct("<4s5H3I2H")
_COMPONENT = re.compile(r"[A-Za-z0-9_][A-Za-z0-9_.-]*")
_DEVICE = re.compile(r"(?:con|prn|aux|nul|com[1-9]|lpt[1-9])")
_PIN = re.compile(r"sha256:[0-9a-f]{64}")


def _need(ok, reason):
    if not ok:
        raise LanguageError("TENSOR_ARCHIVE", reason)


def _name(name):
    _need(type(name) is str and 1 <= len(name) <= MAX_NAME, "invalid ZIP member name")
    parts = name.split("/")
    _need(len(parts) <= 8 and all(
        _COMPONENT.fullmatch(part) and not part.endswith(".")
        and not _DEVICE.fullmatch(part.partition(".")[0].lower())
        for part in parts
    ), "expected a portable relative ZIP member name")


def _directory(raw):
    # Read a single fixed-size footer before constructing any per-member
    # objects. A general ZipFile reader would materialize the directory first.
    end = len(raw) - _END.size
    magic, disk, origin, here, count, length, start, comment = _END.unpack_from(raw, end)
    _need(magic == b"PK\x05\x06" and disk == origin == comment == 0
          and here == count and 1 <= count <= MAX_MEMBERS, "unsupported ZIP footer")
    _need(count * (_CENTRAL.size + 1) <= length <= MAX_DIRECTORY and start + length == end,
          "invalid ZIP directory bounds")

    members = {}
    files, folders = set(), {}
    cursor, local, total = start, 0, 0
    for _ in range(count):
        _need(cursor + _CENTRAL.size <= end, "truncated ZIP directory")
        fields = _CENTRAL.unpack_from(raw, cursor)
        (tag, creator, version, flags, method, _time, _date, crc, packed, size,
         namesize, extra, notes, volume, internal, external, offset) = fields
        _need(tag == b"PK\x01\x02" and creator in (20, 3 * 256 + 20)
              and version == 20 and flags == 0 and method in (0, 8)
              and extra == notes == volume == 0, "unsupported ZIP member format")
        _need(internal in (0, 1) and (external & 0xffff) in (0, 32)
              and stat.S_IFMT(external >> 16) in (0, stat.S_IFREG),
              "ZIP members must be regular files")
        cursor += _CENTRAL.size
        _need(1 <= namesize <= MAX_NAME and cursor + namesize <= end,
              "invalid ZIP member name length")
        label = raw[cursor:cursor + namesize]
        _need(label.isascii(), "ZIP names must be ASCII")
        name = label.decode("ascii")
        _name(name)
        cursor += namesize

        # A file cannot also be a directory. Disallow case aliases even
        # on a case-sensitive host. No path normalization is performed.
        key = name.lower()
        _need(key not in files and key not in folders, "duplicate or aliased ZIP member")
        prefix = name.rpartition("/")[0]
        while prefix:
            folder = prefix.lower()
            _need(folder not in files and folders.setdefault(folder, prefix) == prefix,
                  "inconsistent or shadowed ZIP directory")
            prefix = prefix.rpartition("/")[0]
        files.add(key)

        # Require the same contiguous physical order in both directories.
        # Exact agreement covers method, flags, clock, CRC, sizes and name.
        _need(offset == local and local + _LOCAL.size + namesize <= start,
              "noncontiguous or truncated ZIP member")
        header = _LOCAL.unpack_from(raw, local)
        _need(header[0] == b"PK\x03\x04" and header[1:] == fields[2:12],
              "local and central ZIP headers disagree")
        body = local + _LOCAL.size
        _need(raw[body:body + namesize] == label, "ZIP member names disagree")
        body += namesize
        local = body + packed
        total += size
        _need(local <= start and total <= MAX_DECODED, "ZIP data exceeds declared bounds")
        _need(packed == size if method == 0 else packed >= 2, "invalid ZIP member size")
        members[name] = (body, local, method, size, crc)

    _need(cursor == end and local == start, "extraneous ZIP data")
    return members


def _decode(raw, entry):
    start, stop, method, size, crc = entry
    if method == 0:
        value = raw[start:stop]
    else:
        try:
            decoder = zlib.decompressobj(-zlib.MAX_WBITS)
            value = decoder.decompress(memoryview(raw)[start:stop], size + 1)
        except zlib.error as exc:
            raise LanguageError("TENSOR_ARCHIVE", "invalid ZIP deflate stream") from exc
        _need(decoder.eof and not decoder.unused_data and not decoder.unconsumed_tail,
              "truncated, oversized or trailing ZIP deflate stream")
    _need(len(value) == size and zlib.crc32(value) == crc, "ZIP member length or CRC differs")
    return value


def read_members(raw: bytes, wanted: dict[str, str]) -> dict[str, bytes]:
    """Return only the requested original bytes, matched by exact name and SHA-256."""
    _need(type(raw) is bytes and _END.size <= len(raw) <= MAX_ARCHIVE,
          "expected bounded ZIP archive bytes")
    _need(type(wanted) is dict and 1 <= len(wanted) <= MAX_MEMBERS,
          "select a bounded nonempty mapping of ZIP members to digests")
    for name, pin in wanted.items():
        _name(name)
        _need(type(pin) is str and len(pin) == 71 and _PIN.fullmatch(pin),
              "use a prefixed SHA-256 ZIP member digest")
    entries = _directory(raw)
    _need(wanted.keys() <= entries.keys(), "missing selected ZIP member")
    result = {}
    for name, pin in wanted.items():
        value = _decode(raw, entries[name])
        _need("sha256:" + sha256(value).hexdigest() == pin, "ZIP member digest differs")
        result[name] = value
    return result
