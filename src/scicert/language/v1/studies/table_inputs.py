"""Lower declared data-only tables to the existing exact SciCert value boundary."""
from __future__ import annotations

import csv
from fractions import Fraction as Q
import io
import re

from .. import quantity_kinds
from ..ast import LanguageError
from ..physical_source import _record
from ..runtime import EnumValue, Quantity, RecordValue
from ..types import unit_info
from .balance import require
from .portable import valid_path
from .workflow import literal

DECIMAL = re.compile(r"[+-]?(?:0|[1-9][0-9]*)(?:\.[0-9]+)?(?:[eE]([+-]?[0-9]{1,3}))?")
NAME = re.compile(r"[a-zA-Z_][a-zA-Z0-9_]{0,127}")


def _annotation(typ, aliases, node):
    """Follow local, concrete type names without discarding unit spelling."""
    seen = set()
    while True:
        require(getattr(typ, "kind", None) == "type", "Expected a concrete CSV field type", node)
        name = typ["name"]
        if name not in aliases:
            return typ
        if name in seen:
            raise LanguageError("TYPE_CYCLE", f"cyclic type definition {name}", node.span)
        if len(seen) >= 64:
            raise LanguageError("TYPE_RESOURCE_LIMIT", "CSV type alias chain exceeds its depth bound", node.span)
        seen.add(name)
        decl = aliases[name]
        require(not typ["args"] and not decl["generics"], "Use concrete local CSV type aliases", node)
        typ = decl["type"]


def _scalar_column(typ, member, label):
    if typ.get("name") in ("Integer", "Rational", "Bool", "String") and not typ["args"]:
        return typ["name"]
    require(typ.get("name") == "Quantity" and len(typ["args"]) in (1, 3)
            and all(type(arg) is str for arg in typ["args"]),
            f"CSV field {label} needs a scalar or an explicit physical unit", member)
    unit = typ["args"][0]
    try:
        unit_info(unit)
        if len(typ["args"]) == 3:
            _, catalog, kind = typ["args"]
            quantity_kinds.single(catalog, kind)
            return {"unit": unit, "catalog": catalog, "member": kind}
    except LanguageError as error:
        raise LanguageError(error.code, error.message, member.span) from error
    return unit


def _optional_group(decl, member, records, columns, aliases):
    """A blank column or complete blank group selects the nullary case."""
    cases = decl["cases"]
    empty = [case for case in cases if not case["types"]]
    full = [case for case in cases if len(case["types"]) == 1]
    require(not decl["generics"] and len(cases) == 2 and len(empty) == len(full) == 1,
            "Use a concrete enum with one absent case and one payload case", member)
    typ = _annotation(full[0]["types"][0], aliases, member)
    record = records.get(typ.get("name"))
    if record is None:
        fields = {member["name"]: _scalar_column(typ, member, member["name"])}
    else:
        require(not record["generics"] and not typ["args"] and record["members"],
                "Use a concrete nonempty payload record", member)
        fields = {}
        for sub in record["members"]:
            key = sub["name"]
            require(key not in fields, "Duplicate payload field " + key, sub)
            fields[key] = _scalar_column(_annotation(sub["type"], aliases, sub), sub, member["name"] + "." + key)
    require(columns.keys().isdisjoint(fields), "Optional measurements must use distinct CSV columns", member)
    columns.update(fields)
    return {"enum": decl["name"], "missing": empty[0]["name"], "present": full[0]["name"],
            "payload": record["name"] if record is not None else None, "fields": list(fields)}


def _input_schema(name, table, module, block):
    """Use the original field annotations, including unit scales lost after type lowering."""
    require(table["schema"] == "input" and not table.keys() & {"row", "columns", "many"},
            'Use schema: "input" alone for the row shape, or declare row and columns explicitly', block)
    inputs = [d for d in module.declarations if d.kind == "input" and d["name"] == name]
    require(len(inputs) == 1, f"Declare input {name} exactly once", block)
    aliases = {d["name"]: d for d in module.declarations if d.kind == "type_alias"}
    annotation = _annotation(inputs[0]["type"], aliases, inputs[0])
    many = annotation.get("name") == "Array"
    if many:
        require(len(annotation["args"]) == 1, "Use Array<Row> for a table", annotation)
        annotation = _annotation(annotation["args"][0], aliases, inputs[0])
    require(getattr(annotation, "kind", None) == "type" and not annotation["args"],
            "Use a local record or an array of records for the input schema", inputs[0])
    records = [d for d in module.declarations if d.kind == "record" and d["name"] == annotation["name"]]
    require(len(records) == 1 and not records[0]["generics"],
            "Use a concrete local CSV record or specify the original columns explicitly", annotation)
    local = {d["name"]: d for d in module.declarations if d.kind == "record"}
    enums = {d["name"]: d for d in module.declarations if d.kind == "enum"}
    groups, columns = {}, {}
    for member in records[0]["members"]:
        field, typ = member["name"], _annotation(member["type"], aliases, member)
        require(field not in columns and field not in groups, "Duplicate CSV field " + field, member)
        decl = enums.get(typ.get("name"))
        if decl is None:
            columns[field] = _scalar_column(typ, member, name + "." + field)
        else:
            require(not typ["args"], "Use a concrete optional field type", member)
            groups[field] = _optional_group(decl, member, local, columns, aliases)
    return {**{k: v for k, v in table.items() if k != "schema"},
            "row": annotation["name"], "columns": columns, "many": many}, groups


def spec(block, *, predict, module=None, name=None, checked=None):
    table = literal(block)
    if type(table) is dict and type(table.get("file")) is str and table["file"].endswith(".json"):
        from .tree_inputs import tree_spec
        return tree_spec(table, name, checked, block, predict=predict)
    groups = {}
    derived = type(table) is dict and "schema" in table
    if derived:
        require(module is not None and name is not None, "An input schema requires its source module", block)
        table, groups = _input_schema(name, table, module, block)
    mandatory = {"file", "columns", "row"}
    optional = {"many", "maximum", "key"} | ({"available", "cutoff"} if predict else set())
    require(type(table) is dict and mandatory <= table.keys() <= mandatory | optional,
            "Declare a data file, row type and columns", block)
    require(type(table["file"]) is str and table["file"].endswith(".csv")
            and "/" not in table["file"] and valid_path(table["file"])
            and type(table["row"]) is str and NAME.fullmatch(table["row"]),
            "Use a CSV beside the study and a declared record type", block)
    columns = table["columns"]
    require(type(columns) is dict and 1 <= len(columns) <= 128
            and all(NAME.fullmatch(k) and (type(t) is str or (derived and type(t) is dict))
                    for k, t in columns.items()),
            "Declare one type or physical unit per original field", block)
    for t in columns.values():
        if type(t) is dict:  # Validated from the source annotation in _scalar_column.
            continue
        if t not in ("String", "Bool", "Integer", "Rational"):
            try:
                unit_info(t)
            except LanguageError as e:
                raise LanguageError(e.code, e.message, block.span) from e
    require("key" not in table or type(table["key"]) is str and table["key"] in columns,
            "Declare a unique key from this table", block)
    if predict:
        require(type(table.get("cutoff")) is int and type(table.get("available")) is str
                and columns.get(table["available"]) == "Integer",
                "Use an integer availability clock and decision cutoff in the same declared frame", block)
    material = {"many": True, "maximum": 4096, **table}
    if groups:
        for group in groups.values():
            require(table.get("key") not in group["fields"] and table.get("available") not in group["fields"],
                    "Keys and availability clocks must be required columns", block)
        material["optional_groups"] = groups
    require(type(material["many"]) is bool and type(material["maximum"]) is int
            and 1 <= material["maximum"] <= 65536, "Invalid table shape or row bound", block)
    return material


def table_specs(field, *, predict, module=None, checked=None):
    return {key: spec(item, predict=predict, module=module, name=key, checked=checked)
            for key, item in _record(field).items()}


def _cell(text, kind):
    if not text or len(text) > 4096 or not text.isprintable():
        raise ValueError
    if kind == "String":
        return text
    if kind == "Bool":
        if text not in {"true", "false"}:
            raise ValueError
        return text == "true"
    if len(text) > 256 or not DECIMAL.fullmatch(text):
        raise ValueError
    value = Q(text)
    if kind == "Integer":
        if value.denominator != 1:
            raise ValueError
        return value.numerator
    if kind == "Rational":
        return value
    if type(kind) is dict:
        dimension, scale = unit_info(kind["unit"])
        kinds = quantity_kinds.single(kind["catalog"], kind["member"])
        return quantity_kinds.KindedQuantity(value*scale, tuple(dimension), kinds)
    dimension, scale = unit_info(kind)
    return Quantity(value*scale, tuple(dimension))


def decode_table(raw, description, block):
    """Reject late rows instead of changing exposure by filtering them."""
    if "format" in description:
        from .tree_inputs import FORMAT, decode_tree
        require(description["format"] == FORMAT, "Unknown study input representation", block)
        return decode_tree(raw, description, block)
    columns = description["columns"]
    groups = description.get("optional_groups", {})
    optional = {field for group in groups.values() for field in group["fields"]}
    seen, records = set(), []
    line, field = 1, "header"
    try:
        reader = csv.reader(io.StringIO(raw.decode("utf-8-sig"), newline=""), strict=True)
        header = next(reader, ())
        if set(header) != columns.keys() or len(header) != len(columns):
            missing = next((k for k in columns if k not in header), None)
            column = next((i for i, key in enumerate(header, 1)
                           if key not in columns or key in header[:i-1]), len(header)+1)
            problem = f"missing field {missing}" if missing else "duplicate or unexpected column"
            raise LanguageError("STUDY_CONTRACT", f"{description['file']} row 1, column {column}, {problem}",
                                block.span)
        while True:
            line, field = reader.line_num + 1, "CSV structure"
            row = next(reader, None)
            if row is None:
                break
            require(len(records) < description["maximum"],
                    f"{description['file']} row {line} falls outside the declared table shape "
                    f"(maximum {description['maximum']} records)", block)
            require(len(row) == len(header),
                    f"{description['file']} row {line}, column {min(len(header),len(row))+1} "
                    f"falls outside the declared table shape. Expected {len(header)} fields, got {len(row)}. "
                    "Compare the row to its header before interpreting positions or missing measurements.", block)
            values = {}
            for field, text in zip(header, row):
                if text or field not in optional:
                    values[field] = _cell(text, columns[field])
            nested = {}
            for field, group in groups.items():
                keys = group["fields"]
                present = {k: values.pop(k) for k in keys if k in values}
                if present and len(present) != len(keys):
                    missing = next(k for k in keys if k not in present)
                    raise LanguageError("STUDY_CONTRACT", f"{description['file']} row {line}, field {missing} "
                                        f"has a partial measurement group {field}", block.span)
                if not present:
                    nested[field] = EnumValue(group["enum"], group["missing"])
                else:
                    payload = (RecordValue(group["payload"], present) if group["payload"]
                               else present[keys[0]])
                    nested[field] = EnumValue(group["enum"], group["present"], (payload,))
            values.update(nested)
            if "available" in description:
                require(values[description["available"]] <= description["cutoff"],
                        f"{description['file']} row {line}, field {description['available']} "
                        "was unavailable at the decision cutoff", block)
            if "key" in description:
                key = values[description["key"]]
                require(key not in seen, f"Duplicate scientific unit at row {line}, "
                        f"field {description['key']} in {description['file']}", block)
                seen.add(key)
            records.append(RecordValue(description["row"], values))
    except LanguageError:
        raise
    except (ValueError, ArithmeticError, csv.Error) as error:
        raise LanguageError("STUDY_TABLE", f"Invalid original at row {line}, field {field} in {description['file']}", block.span) from error
    require(records and (description["many"] or len(records) == 1),
            "An empty table or an ambiguous single record cannot supply an observation", block)
    return tuple(records) if description["many"] else records[0]
