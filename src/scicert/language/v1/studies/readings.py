"""Keyed, exact sensor observations for inverse and enclosed studies.

dataset readings {
    source = "readings.csv"; format = "csv"; key = "sample_id";
    raw = {column: "signal", unit: "cm"};
    at = {column: "elapsed", unit: "s"};
}
observation measured {
    role = "fit"; sample = "A01"; table = readings;
    target = tank.depth; sensor = gauge;
}

Use the sample ID as the lookup key. Every row must be used exactly once.
"""
import csv
from dataclasses import dataclass
from fractions import Fraction
from io import StringIO
import re

from scicert.core.codec import raw_digest
from ..ast import LanguageError
from ..physical_source import _text
from ..types import unit_info
from .balance import require
from .experiment import fields

SAMPLE = re.compile(r"[A-Za-z0-9][A-Za-z0-9_.-]{0,95}")
_DECIMAL = re.compile(r"[+-]?(?:[0-9]{1,32}(?:\.[0-9]{1,32})?|\.[0-9]{1,32})(?:[eE]([+-]?[0-9]{1,3}))?")
_TIME = unit_info("s")[0]


@dataclass(frozen=True)
class Reading:
    raw_dimension: tuple
    raw_si: Fraction
    epoch_s: Fraction
    provenance: dict


def observation_fields(block):
    selection = "table" if any(m.get("name") == "table" for m in block["members"]) else "raw at"
    return fields(block, "role sample target sensor " + selection)


def _column(node, *, time=False):
    spec = fields(node, "column unit")
    name, unit = _text(spec["column"]), _text(spec["unit"])
    try:
        dimension, scale = unit_info(unit)
    except LanguageError as exc:
        raise LanguageError(exc.code, exc.message, spec["unit"].span) from exc
    require(not time or dimension == _TIME, "The observation time column needs a time unit", spec["unit"])
    return name, unit, dimension, scale


def _value(text, scale, location, block):
    match = _DECIMAL.fullmatch(text)
    require(match and abs(int(match[1] or 0)) <= 128, f"{location}: expected a bounded finite decimal", block)
    value = Fraction(text) * scale
    require(max(value.numerator.bit_length(), value.denominator.bit_length()) <= 4096,
            f"{location}: converted value exceeds the exact arithmetic limit", block)
    return value


def _read(block, asset, seen):
    spec = fields(block, "source format key raw at")
    filename = _text(spec["source"])
    require(_text(spec["format"]) == "csv" and filename.endswith(".csv"),
            'Specify format = "csv" and a .csv source', block)
    key = _text(spec["key"])
    raw, raw_unit, dimension, scale = _column(spec["raw"])
    at, time_unit, _, seconds = _column(spec["at"], time=True)
    names = {key, raw, at}
    require(len(names) == 3 and all(re.fullmatch(r"[A-Za-z_][A-Za-z0-9_.-]{0,95}", n) for n in names),
            "Give three distinct column names for key, raw reading and time", block)

    content = asset(filename, block)
    require(type(content) is bytes and len(content) <= 65536, "Expected a CSV of at most 65536 bytes", block)
    digest = raw_digest(content)
    require(digest not in seen, f"{filename}: repeated measurement table", block)
    seen.add(digest)
    rows = {}
    try:
        reader = csv.reader(StringIO(content.decode("ascii"), newline=""), strict=True)
        header = next(reader, [])
        require(reader.line_num == 1 and len(header) == 3 and set(header) == names,
                f"{filename}: expected exactly the columns {key}, {raw}, {at}", block)
        for line, cells in enumerate(reader, start=2):
            location = f"{filename}:{line}"
            require(line == reader.line_num and len(cells) == 3,
                    f"{location}: expected one complete reading per line", block)
            require(len(rows) < 16, f"{location}: at most 16 sensor observations per study", block)
            values = dict(zip(header, cells, strict=True))
            sample = values[key]
            require(SAMPLE.fullmatch(sample), f"{location}: invalid sample ID in {key}", block)
            require(sample not in rows, f"{location}: duplicate sample {sample}", block)
            signal = _value(values[raw], scale, f"{location} {raw}", block)
            epoch = _value(values[at], seconds, f"{location} {at}", block)
            origin = dict(dataset=block["name"], declaration_line=block.span.line, source=filename,
                          source_sha256=digest, row=line, key_column=key, key=sample,
                          raw_column=raw, raw_text=values[raw], raw_unit=raw_unit,
                          at_column=at, at_text=values[at], at_unit=time_unit)
            rows[sample] = Reading(dimension, signal, epoch, origin)
    except UnicodeDecodeError as exc:
        raise LanguageError("STUDY_CSV", f"{filename}: expected ASCII CSV", block.span) from exc
    except csv.Error as exc:
        raise LanguageError("STUDY_CSV", f"{filename}:{reader.line_num}: {exc}", block.span) from exc
    require(rows, f"{filename}: no measurement rows", block)
    return rows


def bind_tables(groups, asset):
    """Separate geometry assets and bind each selector to its original measurement."""
    tables, solids, seen = {}, [], set()
    for block in groups["dataset"]:
        if any(m.get("name") == "format" and _text(m["value"]) == "csv" for m in block["members"]):
            tables[block["name"]] = (block, _read(block, asset, seen))
        else:
            solids.append(block)
    selected = {}
    for block in groups["observation"]:
        spec = observation_fields(block)
        if "table" not in spec:
            continue
        table = spec["table"]
        require(table.kind == "name" and table["name"] in tables, "Select a declared measurement table", table)
        _, rows = tables[table["name"]]
        sample = _text(spec["sample"])
        require(sample in rows, f'{table["name"]}: missing or previously selected sample {sample}', spec["sample"])
        selected[block["name"]] = rows.pop(sample)
    for name, (block, rows) in tables.items():
        if rows:
            first = next(iter(rows.values())).provenance
            raise LanguageError("STUDY_CSV", f'{first["source"]}:{first["row"]}: unused sample '
                                f'{first["key"]} in {name}', block.span)
    return {**groups, "dataset": solids, "table_rows": selected}
