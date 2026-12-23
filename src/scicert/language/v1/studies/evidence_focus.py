"""Source-selected scalar and tagged readouts of existing evidence-study values.

Selectors never run author code. Their roots are the same sealed result,
baseline and subsequent effect already present in the complete receipt.
"""
from decimal import Decimal, localcontext
import json

from ..exact_wire import parse_rational
from ..physical_source import _record
from ..types import array_type
from .balance import require


def _path(node):
    parts = []
    while node.kind in {"field", "index"}:
        require(len(parts) < 24, "Use a shorter focus path", node)
        if node.kind == "field":
            parts.append((node["name"], node))
        else:
            indices = node["indices"]
            require(len(indices) == 1, "Use one literal index per focus step", node)
            index = indices[0]
            require(index.kind == "number" and index["text"].isascii()
                    and index["text"].isdecimal() and int(index["text"]) < 65536,
                    "Use a bounded nonnegative literal focus index", index)
            parts.append((int(index["text"]), index))
        node = node["value"]
    require(node.kind == "name" and node["name"] in ("result", "baseline", "effect"),
            "Select a field of result, baseline or effect", node)
    return node["name"], list(reversed(parts))


SCALARS = frozenset({"Bool", "String", "Integer", "Rational", "Quantity"})


def _displayable(typ, checked):
    if typ.name in SCALARS:
        return True
    if typ.name not in checked.enums:
        return False
    # Check every alternative at planning time, including unselected cases.
    # enum_cases instantiates generic payloads using the concrete path type.
    return all(len(payload) <= 4 and all(field.name in SCALARS for field in payload)
               for _, payload in checked.enum_cases(typ))


def lower(block, checked, declared):
    fields = _record(block)
    require(1 <= len(fields) <= 32, "Select between one and 32 focus values", block)
    result = []
    for label, node in fields.items():
        root, parts = _path(node)
        require(len(label) <= 80, "Use a shorter focus label", node)
        typ = checked.binding_types[root]
        path = root
        for key, segment in parts:
            if isinstance(key, str):
                require(typ.name == "Record" or typ.name in checked.records,
                        f"Expected a record at {path}", segment)
                members = dict(checked.record_fields(typ))
                require(key in members, f"Unknown focus field {path}.{key}", segment)
                typ = members[key]
                path += "." + key
            else:
                require(typ.name == "Array", f"Expected an array at {path}", segment)
                element, shape = typ.args
                if shape:
                    require(type(shape[0]) is not int or key < shape[0],
                            f"Index outside the declared shape of {path}", segment)
                typ = array_type(element, shape[1:]) if shape and len(shape) > 1 else element
                path += f"[{key}]"
        require(len(path) <= 512 and _displayable(typ, checked),
                "Select a scalar or an enum with up to four scalar fields per case", node)
        result.append({"label": label, "binding": root, "line": node.span.line,
                       "binding_line": declared[root].span.line, "path": path,
                       "steps": [key for key, _ in parts], "type": typ.export()})
    return result


def _scalar(value, unit):
    kind = value["kind"]
    if kind == "enum":
        tag = value["case"]
        if not value["values"]:
            return tag
        return tag + "(" + ", ".join(_scalar(item, unit) for item in value["values"]) + ")"
    raw = value["value"]
    if kind in ("bool", "string"):
        # Escape control characters in string-valued observations.
        return json.dumps(raw, ensure_ascii=True)
    rendered = raw.removesuffix("/1")
    if len(rendered) > 36:
        number = parse_rational(raw)
        with localcontext() as ctx:
            ctx.prec = 10
            rendered = "≈ " + str(Decimal(number.numerator) / Decimal(number.denominator))
    if kind == "quantity":
        rendered += " " + unit(value["dimension"])
        for factor in value.get("kinds", ()):
            member = json.dumps(factor["member"], ensure_ascii=True)
            power = "" if factor["power"] == 1 else "^" + str(factor["power"])
            rendered += f' [{member} @ {factor["catalog"]}]{power}'
    return rendered


def describe(report, unit):
    for item in report["specification"]["focus"]:
        key = item["binding"]
        phase = "assessment" if key == "effect" else "forecast"
        if key not in report.get(phase, {}):
            # Issue-only and incomparable reports never expose the effect.
            continue
        value = report[phase][key]["value"]
        for step in item["steps"]:
            if type(step) is int:
                if step >= len(value["items"]):
                    text = "unavailable (outside this array)"
                    break
                value = value["items"][step]
            else:
                value = value["fields"][step]
        else:
            text = _scalar(value, unit)
        yield f'  {item["label"]} = {text}  ({item["path"]}, L{item["binding_line"]})'
