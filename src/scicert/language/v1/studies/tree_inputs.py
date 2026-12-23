"""Read ordinary JSON against the selected, checked type of a study input."""
from fractions import Fraction
import json
import re

from ..ast import LanguageError
from ..compiler import decode_type_arguments
from ..quantity_kinds import KindedQuantity
from ..runtime import EnumValue, Quantity, RecordValue
from ..types import array_type, nominal_arguments, unit_info
from .balance import require
from .portable import valid_path

FORMAT = "source-json/1"
MAX_BYTES = 131072
MAX_DEPTH = 48
MAX_NODES = 65536
DECIMAL = re.compile(r"-?(?:0|[1-9][0-9]*)(?:\.[0-9]+)?(?:[eE][+-]?[0-9]{1,3})?")
RATIO = re.compile(r"-?(?:0|[1-9][0-9]*)/[1-9][0-9]*")


def _describe(checked, typ, block):
    """Intern concrete types, including recursive references and nominal arguments."""
    index, types = {}, []

    def add(t, depth=0):
        if t in index:
            return index[t]
        require(depth <= MAX_DEPTH and len(types) < 512, "Input type graph exceeds its bound", block)
        i = index[t] = len(types)
        desc = {"kind": t.name}
        types.append(desc)

        def ref(child):
            return add(child, depth+1)

        if t.name == "Array":
            element, shape = t.args
            child = array_type(element, shape[1:]) if shape and len(shape) > 1 else element
            desc.update(items=ref(child), length=shape[0] if shape else None)
        elif t.name in checked.records or t.name in checked.enums:
            args = [v if type(v) is int else v.export() for v in nominal_arguments(t)]
            desc.update(name=t.name, arguments=args)
            if t.name in checked.records:
                desc.update(kind="record", fields={k: ref(v) for k, v in checked.record_fields(t)})
            else:
                desc.update(kind="enum", cases={k: [ref(v) for v in items] for k, items in checked.enum_cases(t)})
        elif t.name == "Quantity":
            desc.update(dimension=list(t.args[0]), kinds=[list(k) for k in t.args[1]] if len(t.args) > 1 else [])
        else:
            require(t.name in {"Bool", "String", "Integer", "Rational", "Real"},
                    f"No ordinary JSON representation for {t.name}", block)
        return i

    add(typ)
    return types


def tree_spec(table, name, checked, block, *, predict):
    required = {"file", "schema"} | ({"available", "cutoff"} if predict else set())
    optional = {"key", "maximum"} | ({"envelope"} if predict else set())
    require(required <= table.keys() <= required | optional and table["schema"] == "input"
            and valid_path(table["file"]) and "/" not in table["file"]
            and checked is not None and name in checked.input_types,
            "Use a JSON original beside the program and its declared input schema", block)
    types = _describe(checked, checked.input_types[name], block)
    many = types[0]["kind"] == "Array"
    row = types[types[0]["items"]] if many else types[0]
    fields = row.get("fields", {})
    maximum = table.get("maximum", MAX_NODES)
    require(type(maximum) is int and 1 <= maximum <= MAX_NODES, "Invalid JSON node limit", block)
    if "key" in table:
        key = table["key"]
        require(type(key) is str and key in fields and types[fields[key]]["kind"] in ("Integer", "String"),
                "Use a required integer or string field for the unit key", block)
    if predict:
        clock = table["available"]
        envelope = table.get("envelope", False)
        require(type(clock) is str and re.fullmatch(r"[a-zA-Z_][a-zA-Z0-9_]{0,127}", clock)
                and type(table["cutoff"]) is int and type(envelope) is bool
                and (clock != "data" if envelope else clock in fields)
                and all(types[t["fields"][clock]]["kind"] == "Integer"
                        for t in types if clock in t.get("fields", {})),
                "Declare a required integer receipt time per record or select a dated envelope", block)
    return {**table, "maximum": maximum, "format": FORMAT, "types": types, "input": name}


class _Object(list):
    """Keep all member pairs until the decoder knows the path to a duplicate."""


class _Number(str):
    """Keep the original decimal spelling until the decoder knows its type."""


def decode_tree(raw, spec, block):
    types, remaining = spec["types"], spec["maximum"]
    clock = spec.get("available")
    arguments = {i: decode_type_arguments(t["arguments"]) for i, t in enumerate(types) if "arguments" in t}
    root = spec["input"]

    def fail(path, reason):
        raise LanguageError("STUDY_JSON", f"{spec['file']} at {path} — {reason}", block.span)

    def fields(value, expected, path):
        if type(value) is not _Object:
            fail(path, "expected an object")
        result = {}
        for key, member in value:
            if key not in expected:
                fail(path, "unexpected field")
            if key in result:
                fail(path+"."+key, "duplicate field")
            result[key] = member
        for key in expected:
            if key not in result:
                fail(path+"."+key, "missing field")
        return result

    def number(value, path, integer=False):
        numeric = type(value) is _Number and len(value) <= 256 and DECIMAL.fullmatch(value)
        ratio = not integer and type(value) is str and len(value) <= 256 and RATIO.fullmatch(value)
        if not (numeric or ratio):
            fail(path, "expected a bounded exact number")
        result = Fraction(str(value))
        if integer and result.denominator != 1:
            fail(path, "expected an integer")
        return result.numerator if integer else result

    def on_time(value, path):
        if value > spec["cutoff"]:
            fail(path, "unavailable at the decision cutoff")

    def decode(value, i, path, depth=0):
        nonlocal remaining
        remaining -= 1
        if depth > MAX_DEPTH or remaining < 0:
            fail(path, "input exceeds the declared node or depth bound")
        desc = types[i]
        kind = desc["kind"]
        if kind == "Array":
            if type(value) is not list or (desc["length"] is not None and len(value) != desc["length"]):
                fail(path, "wrong array shape")
            return tuple(decode(v, desc["items"], f"{path}[{j}]", depth+1) for j, v in enumerate(value))
        if kind == "record":
            members = fields(value, desc["fields"], path)
            result = {}
            for key, child in desc["fields"].items():
                location = path+"."+key
                result[key] = decode(members[key], child, location, depth+1)
                if key == clock:
                    on_time(result[key], location)
            return RecordValue(desc["name"], result, arguments[i])
        if kind == "enum":
            if type(value) is str:
                case, items = value, []
            elif type(value) is _Object and len(value) == 1:
                case, payload = value[0]
                arity = len(desc["cases"].get(case, ()))
                items = [payload] if arity == 1 else payload
                if not arity:
                    fail(path, "expected a known payload case or a bare case name")
            else:
                fail(path, "expected one named alternative")
            targets = desc["cases"].get(case)
            if targets is None or type(items) is not list or len(items) != len(targets):
                fail(path, "unknown alternative or wrong payload count")
            payload = tuple(decode(v, target, f"{path}.{case}[{j}]", depth+1)
                            for j, (v, target) in enumerate(zip(items, targets)))
            return EnumValue(desc["name"], case, payload, arguments[i])
        if kind == "Quantity":
            parts = fields(value, ("value", "unit"), path)
            unit = parts["unit"]
            if type(unit) is not str:
                fail(path+".unit", "expected a unit expression")
            try:
                dim, scale = unit_info(unit)
            except LanguageError:
                fail(path+".unit", "invalid physical unit")
            if list(dim) != desc["dimension"]:
                fail(path+".unit", "wrong physical dimension")
            magnitude = number(parts["value"], path+".value") * scale
            if desc["kinds"]:
                return KindedQuantity(magnitude, tuple(dim), tuple(tuple(k) for k in desc["kinds"]))
            return Quantity(magnitude, tuple(dim))
        if kind in ("Integer", "Rational", "Real"):
            return number(value, path, kind == "Integer")
        if kind == "String" and type(value) is str and len(value) <= 4096 and value.isprintable():
            return value
        if kind == "Bool" and type(value) is bool:
            return value
        fail(path, "expected "+kind)

    if type(raw) is not bytes or not 0 < len(raw) <= MAX_BYTES:
        fail(root, "invalid or oversized original")
    try:
        data = json.loads(raw.decode("utf-8"), object_pairs_hook=_Object,
                          parse_float=_Number, parse_int=_Number, parse_constant=_Number)
    except json.JSONDecodeError as error:
        fail(root, f"invalid JSON at line {error.lineno}, column {error.colno}")
    except (UnicodeError, RecursionError, ValueError):
        fail(root, "invalid encoding or excessive nesting")
    if spec.get("envelope"):
        wrapper = fields(data, (clock, "data"), root)
        on_time(number(wrapper[clock], root+"."+clock, True), root+"."+clock)
        root += ".data"
        data = wrapper["data"]
    result = decode(data, 0, root)
    many = types[0]["kind"] == "Array"
    if many and not result:
        fail(root, "empty original")
    if "key" in spec:
        seen = set()
        for j, value in enumerate(result if many else (result,)):
            key = value.fields[spec["key"]]
            if key in seen or key == "":
                location = f"{root}[{j}]" if many else root
                fail(location+"."+spec["key"], "missing or duplicate scientific unit")
            seen.add(key)
    return result
