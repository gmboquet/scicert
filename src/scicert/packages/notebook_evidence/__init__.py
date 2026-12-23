"""Bind an original notebook, exported source and retained execution record."""
from collections.abc import Mapping
import re

from scicert.core.budget import Limits
from scicert.core.codec import decode, raw_digest
from scicert.core.errors import require

from ..evidence import original_bytes


NAME = "notebook_evidence"
VERSION = "1.0"
OPERATOR = "review_execution"
_PINS = ("notebook_sha256", "build_sha256", "record_sha256")
CONSTRUCTORS = {OPERATOR: _PINS}
INFERENCE = {OPERATOR}
VALIDATION = set()

REQUEST = "scicert-notebook-execution-selection/1"
BUILD = "scicert-notebook-source-build/1"
RECORD = "scicert-notebook-retained-execution/1"
STATE = "scicert-notebook-declared-state/1"
_LIMITS = Limits(bytes=2_097_152, depth=24, nodes=12_000, string_chars=16_384)
_TOTAL_BYTES = 8_388_608
_MAX_CELLS = 24
_DIGEST = re.compile(r"sha256:[0-9a-f]{64}\Z")
_CELL_ID = re.compile(r"[A-Za-z0-9_-]{1,64}\Z")
_ENVIRONMENT = ("runtime_sha256", "dependencies_sha256", "input_sha256", "initial_state_sha256")


def _pin(value):
    return type(value) is str and _DIGEST.fullmatch(value) is not None


def _fields(value, keys, code):
    require(type(value) is dict and value.keys() == set(keys), code)
    return value


def check_arguments(profile, value):
    require(profile == OPERATOR and isinstance(value, Mapping) and set(value) - {"format"} == set(_PINS)
            and ("format" not in value or value["format"] == "scicert-language-review-execution/1")
            and all(_pin(value[pin]) for pin in _PINS), "NOTEBOOK_SELECTION_FIELDS")


def selected_execution(raw, expected_sha256):
    """Read the separately selected original request before preparing source."""
    require(type(raw) is bytes and len(raw) <= _LIMITS.bytes
            and raw_digest(raw) == expected_sha256, "NOTEBOOK_REQUEST_SELECTION")
    selection = _fields(decode(raw, _LIMITS), ("format", *_PINS), "NOTEBOOK_SELECTION_FIELDS")
    require(selection["format"] == REQUEST, "NOTEBOOK_SELECTION_FIELDS")
    target = {name: selection[name] for name in _PINS}
    check_arguments(OPERATOR, target)
    return target


def _code_cells(raw):
    # The shared language artifact decoder accepts verbatim multiline source
    # strings, rejects duplicate keys, and never evaluates the supplied code.
    from scicert.language.v1.compiler import decode_json

    doc = _fields(decode_json(raw), ("nbformat", "nbformat_minor", "metadata", "cells"), "NOTEBOOK_FORMAT")
    require(type(doc["nbformat"]) is type(doc["nbformat_minor"]) is int
            and doc["nbformat"] == 4 and doc["nbformat_minor"] == 5, "NOTEBOOK_FORMAT")
    require(doc["metadata"] == {
        "kernelspec": {"name": "python3", "language": "python", "display_name": "Python 3"},
    }, "NOTEBOOK_METADATA")
    cells = doc["cells"]
    require(type(cells) is list and 0 < len(cells) <= _MAX_CELLS, "NOTEBOOK_CELLS")
    used = set()
    for count, cell in enumerate(cells, 1):
        _fields(cell, ("id", "cell_type", "metadata", "source", "execution_count", "outputs"), "NOTEBOOK_CELL_FIELDS")
        identifier = cell["id"]
        require(type(identifier) is str and _CELL_ID.fullmatch(identifier) and identifier not in used,
                "NOTEBOOK_CELL_ID")
        used.add(identifier)
        require(cell["cell_type"] == "code" and cell["metadata"] == {} and cell["outputs"] == [],
                "NOTEBOOK_CELL_PROFILE")
        require(type(cell["execution_count"]) is int and cell["execution_count"] == count, "NOTEBOOK_CELL_ORDER")
        source = cell["source"]
        if type(source) is list:
            require(all(type(line) is str for line in source), "NOTEBOOK_CELL_SOURCE")
            source = "".join(source)
        require(type(source) is str and source and "\r" not in source and "\0" not in source, "NOTEBOOK_CELL_SOURCE")
        yield identifier, source.encode()


def _export(cells):
    return b"".join(b"# cell " + identifier.encode("ascii") + b"\n" + source
                    + (b"" if source.endswith(b"\n") else b"\n") for identifier, source in cells)


def verify(profile, value, store, request):
    """Validate retained identities. Do not run cells or authenticate history."""
    check_arguments(profile, value)
    target = {name: value[name] for name in _PINS}
    require(type(request) is bytes and decode(request, _LIMITS) == {"format": REQUEST, **target},
            "NOTEBOOK_REQUEST_BINDING")
    originals = {}
    remaining = _TOTAL_BYTES - len(request)

    def original(pin):
        nonlocal remaining
        require(_pin(pin), "NOTEBOOK_ORIGINAL_PIN")
        if pin not in originals:
            raw = original_bytes(store, pin, error_code="NOTEBOOK_ORIGINAL_PIN", nonempty=True)
            remaining -= len(raw)
            require(len(raw) <= _LIMITS.bytes and remaining >= 0, "NOTEBOOK_BYTE_LIMIT")
            originals[pin] = raw
        return originals[pin]

    def document(pin, format_id, keys, code):
        result = _fields(decode(original(pin), _LIMITS), ("format", *keys), code)
        require(result["format"] == format_id, code)
        return result

    notebook_pin, build_pin, record_pin = (target[name] for name in _PINS)
    cells = list(_code_cells(original(notebook_pin)))
    build = document(build_pin, BUILD, ("notebook_sha256", "artifact_sha256", *_ENVIRONMENT), "NOTEBOOK_BUILD_FIELDS")
    require(build["notebook_sha256"] == notebook_pin, "NOTEBOOK_BUILD_SOURCE")
    require(original(build["artifact_sha256"]) == _export(cells), "NOTEBOOK_BUILD_EXPORT")
    for name in _ENVIRONMENT:
        original(build[name])

    def state(pin):
        result = document(pin, STATE, ("values",), "NOTEBOOK_STATE_FIELDS")
        require(type(result["values"]) is dict, "NOTEBOOK_STATE_FIELDS")
        return result["values"]

    initial = build["initial_state_sha256"]
    require(state(initial) == {}, "NOTEBOOK_INITIAL_STATE")
    record = document(record_pin, RECORD, ("build_sha256", "cells", "output_sha256", *_ENVIRONMENT),
                      "NOTEBOOK_RECORD_FIELDS")
    require(record["build_sha256"] == build_pin
            and all(record[name] == build[name] for name in _ENVIRONMENT), "NOTEBOOK_EXECUTED_BUILD")
    trace = record["cells"]
    require(type(trace) is list and len(trace) == len(cells), "NOTEBOOK_TRACE_CELL_ORDER")
    before = initial
    for count, ((identifier, source), row) in enumerate(zip(cells, trace, strict=True), 1):
        _fields(row, ("id", "count", "code_sha256", "before_sha256", "after_sha256"), "NOTEBOOK_TRACE_FIELDS")
        require(row["id"] == identifier and type(row["count"]) is int and row["count"] == count,
                "NOTEBOOK_TRACE_CELL_ORDER")
        require(row["code_sha256"] == raw_digest(source), "NOTEBOOK_EXECUTED_CELL")
        require(row["before_sha256"] == before, "NOTEBOOK_STATE_CHAIN")
        before = row["after_sha256"]
        state(before)
    original(record["output_sha256"])
    return {
        "status": "OPEN",
        "notebook_execution": {
            "format": "scicert-notebook-execution-correspondence/1",
            **target,
            "request_sha256": raw_digest(request), "export_sha256": build["artifact_sha256"],
            **{name: record[name] for name in _ENVIRONMENT},
            "ordered_cells": trace, "final_declared_state_sha256": before,
            "output_sha256": record["output_sha256"], "recorded_identity_bound": True,
            "historical_execution_authenticated": False,
            "unrecorded_state_exclusion_established": False,
            "foreign_binary_semantics_established": False,
            "numerical_witness_checked": False,
        },
    }
