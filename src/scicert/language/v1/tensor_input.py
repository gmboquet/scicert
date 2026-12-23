"""Declarative extraction from exposed, digest-selected forecast documents.

This adapter cannot open paths, join an assessment role, attest authenticity
or promote development inputs to decision-time observations.
"""
from __future__ import annotations

from base64 import b64decode, b64encode
from binascii import Error as Base64Error
from decimal import Decimal
from fractions import Fraction
from hashlib import sha256
import json
import re
import zlib

from scicert.numerics.ieee import decode_ieee, round_ieee
from . import compiler
from .ast import LanguageError

FORMAT = "scicert-tensor-input/1"
MAX_PLAN = 256_000
MAX_SOURCES = 8
MAX_VALUES = 65_536
NAME = re.compile(r"[A-Za-z_][A-Za-z0-9_]{0,127}")
DECIMAL = re.compile(r"-?(?:0|[1-9][0-9]*)(?:\.[0-9]+)?(?:[eE][+-]?[0-9]{1,3})?")


def _need(ok, why):
    if not ok:
        raise LanguageError("TENSOR_INPUT", why)


def _pin(raw):
    return "sha256:" + sha256(raw).hexdigest()


def _identifier(s):
    return type(s) is str and NAME.fullmatch(s)


def _decimal(text):
    _need(type(text) is str and len(text) <= 96 and DECIMAL.fullmatch(text),
          "invalid or excessive decimal token")
    return Decimal(text)


def _object(items):
    out = {}
    for key, item in items:
        _need(key not in out, "duplicate archive key")
        out[key] = item
    return out


def _integer(s):
    _need(len(s) <= 96, "oversized archive integer")
    return int(s)


def _document(raw):
    # Archive decimals are data. Neither the plan nor the scientific wire
    # admits implicit floating point. Never pass binary floats to the compiler.
    try:
        doc = json.loads(raw.decode("utf-8"), object_pairs_hook=_object,
                         parse_int=_integer, parse_float=_decimal, parse_constant=_decimal)
    except (UnicodeError, json.JSONDecodeError, RecursionError):
        raise LanguageError("TENSOR_INPUT", "invalid archive encoding or nesting") from None
    _need(type(doc) is dict, "a source must be a JSON object")
    pending = [(doc, 0)]
    nodes = 0
    while pending:
        obj, depth = pending.pop()
        nodes += 1
        _need(nodes <= compiler.MAX_ARTIFACT_NODES and depth <= compiler.MAX_ARTIFACT_DEPTH,
              "archive exceeds the node or depth limit")
        if type(obj) is dict:
            pending.extend((x, depth+1) for pair in obj.items() for x in pair)
        elif type(obj) is list:
            pending.extend((x, depth+1) for x in obj)
        elif type(obj) is str:
            _need(not re.search(r"[\ud800-\udfff]", obj), "archive contains an unpaired surrogate")
    return doc


def _at(docs, path):
    _need(type(path) is list and 2 <= len(path) <= 32 and _identifier(path[0])
          and path[0] in docs, "invalid source slot or member path")
    obj = docs[path[0]]
    for k in path[1:]:
        if type(obj) is list:
            _need(type(k) is int and 0 <= k < len(obj), "invalid member index")
        else:
            _need(type(obj) is dict and type(k) is str and k in obj, "missing archive member")
        obj = obj[k]
    return obj


def _binary64(x):
    _need(type(x) in (int, Decimal), "binary64 selection requires a numeric token")
    value = Fraction(x)
    lo = round_ieee(value, format="binary64", direction="down")
    hi = round_ieee(value, format="binary64", direction="up")
    _need(lo.finite and hi.finite, "binary64 token outside finite range")
    # Adjacent finite IEEE endpoints, nearest with ties to the even significand.
    return min((lo, hi), key=lambda v: (abs(v.value - value), v.bits & 1)).value


def _wire(x):
    if type(x) is Fraction:
        return {"kind": "number", "value": f"{x.numerator}/{x.denominator}"}
    _need(type(x) in (bool, int, str) and (type(x) is not str or len(x) <= 4096),
          "fields must be bounded scalars or explicit numeric selections")
    return x


def _row(member, n):
    _need(type(member) is dict and type(member.get("zlib_base64_f32le")) is str,
          "expected a compressed little-endian binary32 member")
    encoded = member["zlib_base64_f32le"]
    size = 4*n
    _need(len(encoded) <= 2*size + 1024, "compressed member exceeds the size budget")
    try:
        packed = b64decode(encoded, validate=True)
        _need(b64encode(packed).decode("ascii") == encoded, "noncanonical base64 member")
        stream = zlib.decompressobj()
        raw = stream.decompress(packed, size + 1)
    except (ValueError, Base64Error, zlib.error):
        raise LanguageError("TENSOR_INPUT", "invalid base64 or compressed stream") from None
    _need(len(raw) == size and stream.eof and not stream.unused_data and not stream.unconsumed_tail,
          "invalid row shape, truncated member or trailing stream")
    _need(member.get("sha256") == sha256(raw).hexdigest(), "row differs from its original digest")
    numbers = []
    for start in range(0, size, 4):
        x = decode_ieee(int.from_bytes(raw[start:start+4], "little"), format="binary32")
        _need(x.finite, "nonfinite binary32 row")
        numbers.append(_wire(x.value))
    return raw, numbers


def _operand(expr, docs, rows):
    _need(type(expr) is dict and len(expr) == 1, "expected one tensor operand")
    op, value = next(iter(expr.items()))
    if op == "literal":
        return value
    if op == "decimal":
        return _decimal(value)
    if op == "hash":
        _need(type(value) is list and 1 <= len(value) <= len(rows)
              and all(_identifier(k) and k in rows for k in value) and len(set(value)) == len(value),
              "hash needs distinct named rows in order")
        return sha256(b"".join(rows[k] for k in value)).hexdigest()
    _need(op in ("at", "length", "binary64"), "unknown tensor operand")
    obj = _at(docs, value)
    if op == "length":
        _need(type(obj) is list, "length requires a list")
        return len(obj)
    if op == "binary64":
        return _binary64(obj)
    return obj


def _equal(a, b, fuel):
    # Do not let Python silently equate e.g. true with row index 1.
    fuel[0] -= 1
    _need(fuel[0] >= 0, "excessive metadata comparisons")
    if type(a) in (int, Decimal, Fraction) and type(b) in (int, Decimal, Fraction):
        return Fraction(a) == Fraction(b)
    if type(a) is not type(b):
        return False
    if type(a) is list:
        return len(a) == len(b) and all(_equal(u, v, fuel) for u, v in zip(a, b))
    if type(a) is dict:
        return len(a) == len(b) and all(k in b and _equal(a[k], b[k], fuel) for k in a)
    if type(a) is str:
        _need(max(len(a), len(b)) <= 4096, "compare large objects by digest")
    return a == b


def _checks(checks, docs, rows):
    _need(type(checks) is list and len(checks) <= 256, "invalid check list")
    fuel = [MAX_VALUES]
    for index, check in enumerate(checks):
        _need(type(check) is list and len(check) == 3 and check[0] in ("eq", "ne", "lt", "le"),
              "expected [comparison, left, right]")
        op, left, right = check
        a, b = (_operand(e, docs, rows) for e in (left, right))
        if op in ("eq", "ne"):
            ok = _equal(a, b, fuel) == (op == "eq")
        else:
            _need(all(type(x) in (Decimal, int, Fraction) for x in (a, b)), "ordered checks need numbers")
            ok = Fraction(a) < Fraction(b) if op == "lt" else Fraction(a) <= Fraction(b)
        _need(ok, f"archive condition {index} failed")


def select_plan(raw, plan_sha256):
    """Check exposed declarations before accepting any document bytes."""
    _need(type(raw) is bytes and len(raw) <= MAX_PLAN and _pin(raw) == plan_sha256,
          "select the exact tensor declaration")
    plan = compiler.decode_json(raw)
    _need(type(plan) is dict and set(plan) == {"format", "sources", "input", "record", "fields", "checks"}
          and plan["format"] == FORMAT and _identifier(plan["input"]) and _identifier(plan["record"]),
          "expected a named tensor input and nominal record")
    sources, fields = plan["sources"], plan["fields"]
    _need(type(sources) is dict and 1 <= len(sources) <= MAX_SOURCES, "invalid source count")
    for slot, spec in sources.items():
        _need(_identifier(slot) and type(spec) is dict and set(spec) == {"sha256", "role"}
              and spec["role"] in ("exposed-forecast", "exposed-metadata")
              and type(spec["sha256"]) is str and re.fullmatch("sha256:[a-f0-9]{64}", spec["sha256"]),
              "only pinned exposed development documents are supported")
    _need(type(fields) is dict and 1 <= len(fields) <= 128 and all(_identifier(k) for k in fields),
          "invalid record fields")
    return plan


def bind_tensors(plan_bytes, plan_sha256, documents):
    plan = select_plan(plan_bytes, plan_sha256)
    sources = plan["sources"]
    _need(type(documents) is dict and set(documents) == set(sources)
          and all(type(raw) is bytes for raw in documents.values())
          and sum(map(len, documents.values())) <= compiler.MAX_WIRE_BYTES,
          "supply the exact source roster within one aggregate wire budget")
    _need(all(_pin(documents[k]) == spec["sha256"] for k, spec in sources.items()),
          "source identity differs from the declaration")
    docs = {k: _document(raw) for k, raw in documents.items()}
    rows, evidence, fields = {}, {}, {}
    count = 0
    for name, expr in plan["fields"].items():
        if type(expr) is not dict or "row" not in expr:
            continue
        _need(set(expr) == {"row", "length"}, "row needs an exact shape")
        path, n = expr["row"], expr["length"]
        _need(type(n) is int and 1 <= n <= MAX_VALUES-count, "invalid row length or total")
        obj = _at(docs, path)
        _need(sources[path[0]]["role"] == "exposed-forecast", "metadata cannot supply a forecast row")
        raw, fields[name] = _row(obj, n)
        rows[name] = raw
        evidence[name] = dict(path=path, length=n, sha256=_pin(raw), encoding="zlib_base64_f32le")
        count += n
    _need(count > 0, "expected at least one tensor row")
    _checks(plan["checks"], docs, rows)
    for name, expr in plan["fields"].items():
        if name not in rows:
            fields[name] = _wire(_operand(expr, docs, rows))
    wire = compiler.canonical({plan["input"]: dict(kind="record", type=plan["record"], fields=fields)})
    receipt = dict(format="scicert-tensor-transformation/1", plan_sha256=plan_sha256, sources=sources,
                   input=plan["input"], record=plan["record"], rows=evidence, elements=count,
                   checks=len(plan["checks"]), inputs_sha256=_pin(wire),
                   binary64="nearest-even-finite", input_authentication=False, rsi_eligibility=False)
    receipt["identity"] = compiler.digest(receipt)
    return wire, receipt
