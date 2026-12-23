"""Versioned, immutable syntax interface shared by the 1.0 frontend and runtime."""
from __future__ import annotations

from dataclasses import dataclass
from hashlib import sha256
from types import MappingProxyType
from typing import Any, Mapping


def freeze(value: Any) -> Any:
    if isinstance(value, Mapping):
        return MappingProxyType({k: freeze(v) for k, v in value.items()})
    if isinstance(value, (list, tuple)):
        return tuple(freeze(v) for v in value)
    return value


@dataclass(frozen=True)
class Span:
    """Half-open UTF-8 byte offsets and one-based start line/column."""
    start: int = 0
    end: int = 0
    line: int = 1
    column: int = 1


@dataclass(frozen=True)
class Node:
    kind: str
    fields: Mapping[str, Any]
    span: Span = Span()

    def __post_init__(self):
        object.__setattr__(self, "fields", freeze(self.fields))

    def __getitem__(self, key):
        return self.fields[key]

    def get(self, key, default=None):
        return self.fields.get(key, default)


@dataclass(frozen=True)
class Module:
    source: bytes
    name: str
    version: str
    declarations: tuple[Node, ...]
    language: str = "1.0"

    @property
    def source_sha256(self):
        return "sha256:" + sha256(self.source).hexdigest()


class LanguageError(ValueError):
    def __init__(self, code: str, message: str, span: Span = Span()):
        self.code, self.message, self.span = code, message, span
        super().__init__(f"{code} at {span.line}:{span.column}: {message}")


def export(value: Any) -> Any:
    if isinstance(value, Node):
        return {"kind": value.kind, "fields": export(value.fields), "span": export(value.span)}
    if isinstance(value, Span):
        return {"start": value.start, "end": value.end, "line": value.line, "column": value.column}
    if isinstance(value, Module):
        return {"language": value.language, "name": value.name, "version": value.version,
                "source_sha256": value.source_sha256, "declarations": export(value.declarations)}
    if isinstance(value, Mapping):
        return {k: export(v) for k, v in value.items()}
    if isinstance(value, (tuple, list)):
        return [export(v) for v in value]
    return value
