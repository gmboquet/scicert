"""Bounded, source-bound parser for the SciCert scientific language slice.

This module intentionally stops at a resolved syntax tree.  It does not type
check units, execute programs, lower to typed IR, or establish compilation.
Offsets in spans are half-open; both Unicode-code-point and UTF-8-byte offsets
are retained so later stages cannot accidentally rebind a different source.
"""
from __future__ import annotations

from dataclasses import dataclass
import hashlib
import json
import math
from typing import TypeAlias

LANGUAGE_VERSION = "0.1"
GRAMMAR_FORMAT = "scicert-scientific-language-grammar/0.1"
GRAMMAR_PATH = "scicert/spec/scientific-language-grammar.json"
EFFECT_NAMES = frozenset({"pure", "random", "io", "solver"})
INTRINSIC_NAMES = frozenset({"array", "interval", "normal", "uniform"})
ITERATION_INTRINSIC = "iterate"
IMPORT_KEYWORD = "import"
KEYWORDS = frozenset({
    "language", "module", "version", "let", "fn", "model", "observation",
    "distribution", "claim", "with", "if", "then", "else", "true", "false",
    "Real", "Bool", "Quantity", "Interval", "Array",
})
SOURCE_KEYWORDS = KEYWORDS | frozenset({IMPORT_KEYWORD})
UNSUPPORTED_WORDS = frozenset({
    "for", "while", "loop", "match", "record", "tensor", "ode",
    "pde", "workflow", "experiment", "return", "async", "await", "python",
})


@dataclass(frozen=True, slots=True)
class Limits:
    """Independent parser budgets; every value must be a positive integer."""

    max_source_bytes: int = 1_000_000
    max_tokens: int = 100_000
    max_depth: int = 128
    max_integer_digits: int = 128
    max_string_bytes: int = 4_096
    max_declarations: int = 1_024
    max_parameters: int = 128
    max_arguments: int = 256
    max_effects: int = 16

    def __post_init__(self) -> None:
        for name, value in vars(self).items() if hasattr(self, "__dict__") else (
            (field, getattr(self, field)) for field in self.__slots__
        ):
            if type(value) is not int or value <= 0:
                raise ValueError(f"{name} must be a positive integer")


DEFAULT_LIMITS = Limits()


@dataclass(frozen=True, slots=True)
class Position:
    """A one-based line/column and zero-based absolute offsets."""

    offset: int
    byte_offset: int
    line: int
    column: int

    def to_dict(self) -> dict[str, int]:
        return {
            "offset": self.offset,
            "byte_offset": self.byte_offset,
            "line": self.line,
            "column": self.column,
        }


@dataclass(frozen=True, slots=True)
class Span:
    start: Position
    end: Position

    def to_dict(self) -> dict[str, object]:
        return {"start": self.start.to_dict(), "end": self.end.to_dict()}


@dataclass(frozen=True, slots=True)
class Diagnostic:
    code: str
    message: str
    span: Span
    source_sha256: str

    def to_dict(self) -> dict[str, object]:
        return {
            "code": self.code,
            "message": self.message,
            "source_sha256": self.source_sha256,
            "span": self.span.to_dict(),
        }


class ParseError(ValueError):
    """A fail-closed diagnostic, including identity of the rejected bytes."""

    def __init__(self, code: str, message: str, span: Span, source_sha256: str):
        self.code = code
        self.message = message
        self.span = span
        self.source_sha256 = source_sha256
        super().__init__(
            f"{code} at {span.start.line}:{span.start.column}: {message}"
        )

    def diagnostic(self) -> dict[str, object]:
        return Diagnostic(
            self.code, self.message, self.span, self.source_sha256
        ).to_dict()


@dataclass(frozen=True, slots=True)
class SourceIdentity:
    text: str
    raw: bytes
    byte_length: int
    sha256: str


@dataclass(frozen=True, slots=True)
class RealAnnotation:
    span: Span


@dataclass(frozen=True, slots=True)
class BoolAnnotation:
    span: Span


@dataclass(frozen=True, slots=True)
class QuantityAnnotation:
    unit: str
    unit_span: Span
    span: Span


@dataclass(frozen=True, slots=True)
class IntervalAnnotation:
    element: Annotation
    span: Span


@dataclass(frozen=True, slots=True)
class ArrayAnnotation:
    element: Annotation
    span: Span


Annotation: TypeAlias = (
    RealAnnotation | BoolAnnotation | QuantityAnnotation | IntervalAnnotation
    | ArrayAnnotation
)


@dataclass(frozen=True, slots=True)
class IntegerLiteral:
    value: int
    span: Span


@dataclass(frozen=True, slots=True)
class RationalLiteral:
    numerator: int
    denominator: int
    span: Span


@dataclass(frozen=True, slots=True)
class StringLiteral:
    value: str
    span: Span


@dataclass(frozen=True, slots=True)
class BooleanLiteral:
    value: bool
    span: Span


@dataclass(frozen=True, slots=True)
class NameExpr:
    name: str
    span: Span


@dataclass(frozen=True, slots=True)
class GroupExpr:
    expression: Expr
    span: Span


@dataclass(frozen=True, slots=True)
class UnaryExpr:
    operator: str
    operand: Expr
    span: Span


@dataclass(frozen=True, slots=True)
class BinaryExpr:
    operator: str
    left: Expr
    right: Expr
    span: Span


@dataclass(frozen=True, slots=True)
class CallExpr:
    callee: NameExpr
    arguments: tuple[Expr, ...]
    span: Span


@dataclass(frozen=True, slots=True)
class QualifiedReference:
    """A source-pinned module path/version/function reference, never an alias."""

    path: tuple[str, ...]
    path_span: Span
    version: str
    version_span: Span
    function: NameExpr
    span: Span

    @property
    def qualified_name(self) -> str:
        return f"{'.'.join(self.path)}@{self.version}:{self.function.name}"


@dataclass(frozen=True, slots=True)
class QualifiedCallExpr:
    callee: QualifiedReference
    arguments: tuple[Expr, ...]
    span: Span


@dataclass(frozen=True, slots=True)
class IterateExpr:
    function: NameExpr
    count: IntegerLiteral
    initial: NameExpr
    callee_span: Span
    span: Span


@dataclass(frozen=True, slots=True)
class IfExpr:
    condition: Expr
    then_expression: Expr
    else_expression: Expr
    span: Span


Expr: TypeAlias = (
    IntegerLiteral | RationalLiteral | StringLiteral | BooleanLiteral | NameExpr
    | GroupExpr | UnaryExpr | BinaryExpr | CallExpr | QualifiedCallExpr | IterateExpr | IfExpr
)


@dataclass(frozen=True, slots=True)
class Effect:
    name: str
    span: Span


@dataclass(frozen=True, slots=True)
class LetDeclaration:
    name: str
    name_span: Span
    annotation: Annotation
    value: Expr
    effects: tuple[Effect, ...]
    span: Span


@dataclass(frozen=True, slots=True)
class Parameter:
    name: str
    name_span: Span
    annotation: Annotation
    span: Span


@dataclass(frozen=True, slots=True)
class FunctionBody:
    statements: tuple[LetDeclaration, ...]
    result: Expr
    span: Span


@dataclass(frozen=True, slots=True)
class FunctionDeclaration:
    name: str
    name_span: Span
    parameters: tuple[Parameter, ...]
    return_annotation: Annotation
    effects: tuple[Effect, ...]
    body: FunctionBody
    span: Span


@dataclass(frozen=True, slots=True)
class ScientificDeclaration:
    kind: str
    name: str
    name_span: Span
    annotation: Annotation
    value: Expr
    effects: tuple[Effect, ...]
    span: Span


Declaration: TypeAlias = LetDeclaration | FunctionDeclaration | ScientificDeclaration


@dataclass(frozen=True, slots=True)
class ModuleDeclaration:
    path: tuple[str, ...]
    path_span: Span
    version: str
    version_span: Span
    span: Span


@dataclass(frozen=True, slots=True)
class ImportDeclaration:
    """A path/version import; exact identity pins are supplied by the resolver."""

    path: tuple[str, ...]
    path_span: Span
    version: str
    version_span: Span
    span: Span


@dataclass(frozen=True, slots=True)
class Module:
    language_version: str
    module: ModuleDeclaration
    imports: tuple[ImportDeclaration, ...]
    declarations: tuple[Declaration, ...]
    source: SourceIdentity
    span: Span


@dataclass(frozen=True, slots=True)
class Token:
    kind: str
    value: str
    span: Span


class _Input:
    def __init__(self, source: str | bytes):
        if type(source) is str:
            try:
                raw = source.encode("utf-8")
            except UnicodeEncodeError as error:
                raw = source.encode("utf-8", "surrogatepass")
                digest = _digest(raw)
                prefix = source[:error.start]
                line = prefix.count("\n") + 1
                column = len(prefix.rsplit("\n", 1)[-1]) + 1
                start = Position(
                    error.start, len(prefix.encode("utf-8")), line, column,
                )
                end = Position(
                    error.end,
                    len(source[:error.end].encode("utf-8", "surrogatepass")),
                    line, column + error.end - error.start,
                )
                raise ParseError(
                    "SOURCE_ENCODING", "source text contains a surrogate code point",
                    Span(start, end), digest,
                ) from None
            text = source
        elif type(source) is bytes:
            raw = source
            try:
                text = raw.decode("utf-8")
            except UnicodeDecodeError as error:
                prefix = raw[:error.start].decode("utf-8", "replace")
                line = prefix.count("\n") + 1
                column = len(prefix.rsplit("\n", 1)[-1]) + 1
                start = Position(len(prefix), error.start, line, column)
                end = Position(len(prefix), error.end, line, column + 1)
                raise ParseError(
                    "SOURCE_ENCODING", "source bytes are not valid UTF-8",
                    Span(start, end), _digest(raw),
                ) from None
        else:
            raise TypeError("source must be str or bytes")
        self.text = text
        self.raw = raw
        self.sha256 = _digest(raw)
        self.offset = 0
        self.byte_offset = 0
        self.line = 1
        self.column = 1

    def position(self) -> Position:
        return Position(self.offset, self.byte_offset, self.line, self.column)

    def span(self, start: Position) -> Span:
        return Span(start, self.position())

    def advance(self) -> str:
        char = self.text[self.offset]
        if char == "\r":
            if self.offset + 1 >= len(self.text) or self.text[self.offset + 1] != "\n":
                start = self.position()
                self.offset += 1
                self.byte_offset += 1
                self.column += 1
                raise ParseError(
                    "SOURCE_ENCODING", "bare carriage returns are not accepted; use LF or CRLF",
                    self.span(start), self.sha256,
                )
            self.offset += 2
            self.byte_offset += 2
            self.line += 1
            self.column = 1
            return "\n"
        self.offset += 1
        self.byte_offset += len(char.encode("utf-8"))
        if char == "\n":
            self.line += 1
            self.column = 1
        else:
            self.column += 1
        return char


def _digest(raw: bytes) -> str:
    return "sha256:" + hashlib.sha256(raw).hexdigest()


def source_sha256(source: str | bytes) -> str:
    """Hash exact UTF-8 bytes (or the supplied bytes), without normalization."""

    if type(source) is str:
        return _digest(source.encode("utf-8"))
    if type(source) is bytes:
        return _digest(source)
    raise TypeError("source must be str or bytes")


class Lexer:
    def __init__(self, data: _Input, limits: Limits):
        self.data = data
        self.limits = limits
        self.tokens: list[Token] = []

    def error(self, code: str, message: str, span: Span) -> None:
        raise ParseError(code, message, span, self.data.sha256)

    def emit(self, kind: str, value: str, start: Position) -> None:
        if len(self.tokens) >= self.limits.max_tokens:
            self.error("RESOURCE_LIMIT", "token budget exceeded", self.data.span(start))
        self.tokens.append(Token(kind, value, self.data.span(start)))

    def run(self) -> list[Token]:
        data = self.data
        while data.offset < len(data.text):
            char = data.text[data.offset]
            start = data.position()
            if char in " \t\n\r":
                data.advance()
                continue
            if char == "#":
                while data.offset < len(data.text) and data.text[data.offset] not in "\r\n":
                    data.advance()
                continue
            if char == '"':
                self.string(start)
                continue
            if "0" <= char <= "9":
                self.number(start)
                continue
            if ("A" <= char <= "Z") or ("a" <= char <= "z") or char == "_":
                data.advance()
                while data.offset < len(data.text):
                    following = data.text[data.offset]
                    if not (("A" <= following <= "Z") or ("a" <= following <= "z")
                            or ("0" <= following <= "9") or following == "_"):
                        break
                    data.advance()
                value = data.text[start.offset:data.offset]
                self.emit(value if value in SOURCE_KEYWORDS else "IDENT", value, start)
                continue
            pair = data.text[data.offset:data.offset + 2]
            if pair in {"==", "!=", "<=", ">=", "->", "::"}:
                data.advance()
                data.advance()
                self.emit(pair, pair, start)
                continue
            if char in "{}()[]<>:;,+-*/^=.!":
                data.advance()
                self.emit(char, char, start)
                continue
            data.advance()
            self.error(
                "SOURCE_TOKEN",
                f"character U+{ord(char):04X} is not admitted outside strings/comments",
                self.data.span(start),
            )
        self.emit("EOF", "", data.position())
        return self.tokens

    def string(self, start: Position) -> None:
        data = self.data
        data.advance()
        while data.offset < len(data.text):
            char = data.text[data.offset]
            if char == '"':
                data.advance()
                value = data.text[start.offset:data.offset]
                self.emit("STRING", value, start)
                return
            if char in "\r\n":
                self.error("UNTERMINATED_STRING", "newline in string literal", data.span(start))
            if ord(char) < 0x20 or ord(char) == 0x7F:
                self.error("INVALID_STRING", "unescaped control character in string", data.span(start))
            if char == "\\":
                data.advance()
                if data.offset >= len(data.text):
                    break
                escape = data.text[data.offset]
                if escape not in '"\\/bfnrtu':
                    escape_start = data.position()
                    data.advance()
                    self.error("INVALID_STRING", "unknown string escape", data.span(escape_start))
                data.advance()
                if escape == "u":
                    for _ in range(4):
                        if data.offset >= len(data.text) or data.text[data.offset] not in "0123456789abcdefABCDEF":
                            self.error("INVALID_STRING", "\\u must be followed by four hexadecimal digits", data.span(start))
                        data.advance()
                continue
            data.advance()
        self.error("UNTERMINATED_STRING", "unterminated string literal", data.span(start))

    def number(self, start: Position) -> None:
        data = self.data
        while data.offset < len(data.text) and "0" <= data.text[data.offset] <= "9":
            data.advance()
        numerator = data.text[start.offset:data.offset]
        kind = "INTEGER"
        if len(numerator) > 1 and numerator.startswith("0"):
            self.error("INVALID_LITERAL", "leading zeroes are not admitted", data.span(start))
        if data.offset < len(data.text) and data.text[data.offset] == "/":
            slash_offset = data.offset
            data.advance()
            denominator_start = data.offset
            while data.offset < len(data.text) and "0" <= data.text[data.offset] <= "9":
                data.advance()
            if data.offset > denominator_start:
                kind = "RATIONAL"
                denominator = data.text[denominator_start:data.offset]
                if len(denominator) > 1 and denominator.startswith("0"):
                    self.error("INVALID_LITERAL", "leading zeroes are not admitted", data.span(start))
                if denominator == "0":
                    self.error("INVALID_LITERAL", "rational denominator must be nonzero", data.span(start))
            else:
                data.offset = slash_offset
                # Recompute the position after looking ahead past '/'.
                data.byte_offset = start.byte_offset + len(numerator.encode("ascii"))
                data.column = start.column + len(numerator)
        value = data.text[start.offset:data.offset]
        self.emit(kind, value, start)


_SIMPLE_ESCAPES = {
    '"': '"', "\\": "\\", "/": "/", "b": "\b", "f": "\f",
    "n": "\n", "r": "\r", "t": "\t",
}


def _decode_string(token: Token, digest: str, limits: Limits) -> str:
    raw = token.value[1:-1]
    output: list[str] = []
    index = 0
    while index < len(raw):
        char = raw[index]
        if char != "\\":
            output.append(char)
            index += 1
            continue
        escape = raw[index + 1]
        if escape != "u":
            output.append(_SIMPLE_ESCAPES[escape])
            index += 2
            continue
        code = int(raw[index + 2:index + 6], 16)
        index += 6
        if 0xD800 <= code <= 0xDBFF:
            if index + 6 > len(raw) or raw[index:index + 2] != "\\u":
                raise ParseError(
                    "INVALID_STRING", "high surrogate must be paired with a low surrogate",
                    token.span, digest,
                )
            low = int(raw[index + 2:index + 6], 16)
            if not 0xDC00 <= low <= 0xDFFF:
                raise ParseError(
                    "INVALID_STRING", "high surrogate must be paired with a low surrogate",
                    token.span, digest,
                )
            code = 0x10000 + ((code - 0xD800) << 10) + (low - 0xDC00)
            index += 6
        elif 0xDC00 <= code <= 0xDFFF:
            raise ParseError(
                "INVALID_STRING", "unpaired low surrogate in string", token.span, digest,
            )
        output.append(chr(code))
    value = "".join(output)
    if len(value.encode("utf-8")) > limits.max_string_bytes:
        raise ParseError(
            "STRING_LIMIT", "decoded string byte budget exceeded", token.span, digest,
        )
    return value


class Parser:
    def __init__(self, data: _Input, limits: Limits):
        self.data = data
        self.limits = limits
        self.tokens = Lexer(data, limits).run()
        self.index = 0
        self.depth = 0

    @property
    def token(self) -> Token:
        return self.tokens[self.index]

    def error(self, code: str, message: str, token: Token | None = None) -> None:
        target = token or self.token
        raise ParseError(code, message, target.span, self.data.sha256)

    def at(self, value: str) -> bool:
        return self.token.value == value

    def take(self, value: str | None = None, kind: str | None = None) -> Token:
        token = self.token
        if value is not None and token.value != value:
            self.error("SOURCE_SYNTAX", f"expected {value!r}, found {token.value!r}")
        if kind is not None and token.kind != kind:
            self.error("SOURCE_SYNTAX", f"expected {kind}, found {token.value!r}")
        self.index += 1
        return token

    def name(self, purpose: str = "name") -> Token:
        if self.token.kind != "IDENT":
            self.error("SOURCE_SYNTAX", f"expected ASCII {purpose}")
        return self.take(kind="IDENT")

    def nested(self) -> None:
        self.depth += 1
        if self.depth > self.limits.max_depth:
            self.error("DEPTH_LIMIT", "syntactic nesting budget exceeded")

    def parse(self) -> Module:
        start = self.token.span.start
        language = self.take("language")
        version = self.take(kind="STRING")
        language_version = _decode_string(version, self.data.sha256, self.limits)
        if language_version != LANGUAGE_VERSION:
            self.error(
                "UNSUPPORTED_LANGUAGE_VERSION",
                f"expected language {LANGUAGE_VERSION!r}", version,
            )
        self.take(";")
        module = self.parse_module_declaration()
        imports: list[ImportDeclaration] = []
        while self.at(IMPORT_KEYWORD):
            if len(imports) >= self.limits.max_declarations:
                self.error("RESOURCE_LIMIT", "import budget exceeded")
            imports.append(self.parse_import_declaration())
        declarations: list[Declaration] = []
        names: dict[str, Span] = {}
        while self.token.kind != "EOF":
            if self.at("module") or self.at("language"):
                self.error("DUPLICATE_DECLARATION", "language/module header must occur once")
            if len(declarations) >= self.limits.max_declarations:
                self.error("RESOURCE_LIMIT", "declaration budget exceeded")
            declaration = self.parse_declaration()
            name = declaration.name
            if name in names:
                self.error(
                    "DUPLICATE_DECLARATION", f"duplicate module declaration {name!r}",
                    Token("IDENT", name, declaration.name_span),
                )
            names[name] = declaration.name_span
            declarations.append(declaration)
        eof = self.take(kind="EOF")
        result = Module(
            language_version, module, tuple(imports), tuple(declarations),
            SourceIdentity(
                self.data.text, self.data.raw, len(self.data.raw), self.data.sha256,
            ),
            Span(language.span.start, eof.span.end),
        )
        _Resolver(result).run()
        return result

    def parse_module_declaration(self) -> ModuleDeclaration:
        start = self.take("module").span.start
        first = self.name("module path component")
        path = [first.value]
        path_start = first.span.start
        path_end = first.span.end
        while self.at("."):
            self.take(".")
            component = self.name("module path component")
            path.append(component.value)
            path_end = component.span.end
        self.take("version")
        version = self.take(kind="STRING")
        value = _decode_string(version, self.data.sha256, self.limits)
        if not value:
            self.error("SOURCE_SYNTAX", "module version must not be empty", version)
        end = self.take(";").span.end
        return ModuleDeclaration(
            tuple(path), Span(path_start, path_end), value, version.span,
            Span(start, end),
        )

    def parse_import_declaration(self) -> ImportDeclaration:
        start = self.take(IMPORT_KEYWORD).span.start
        first = self.name("import path component")
        path = [first.value]
        path_start = first.span.start
        path_end = first.span.end
        while self.at("."):
            self.take(".")
            component = self.name("import path component")
            path.append(component.value)
            path_end = component.span.end
        self.take("version")
        version = self.take(kind="STRING")
        value = _decode_string(version, self.data.sha256, self.limits)
        if not value:
            self.error("SOURCE_SYNTAX", "import version must not be empty", version)
        end = self.take(";").span.end
        return ImportDeclaration(
            tuple(path), Span(path_start, path_end), value, version.span,
            Span(start, end),
        )

    def parse_declaration(self) -> Declaration:
        if self.at("let"):
            declaration = self.parse_let()
            end = self.take(";").span.end
            return LetDeclaration(
                declaration.name, declaration.name_span, declaration.annotation,
                declaration.value, declaration.effects,
                Span(declaration.span.start, end),
            )
        if self.at("fn"):
            return self.parse_function()
        for kind in ("model", "observation", "distribution", "claim"):
            if self.at(kind):
                return self.parse_scientific(kind)
        if self.token.kind == "IDENT" and self.token.value in UNSUPPORTED_WORDS:
            self.error("UNSUPPORTED_CONSTRUCT", f"{self.token.value!r} is outside this syntax slice")
        self.error("SOURCE_SYNTAX", "expected a let, function, or scientific declaration")

    def parse_let(self) -> LetDeclaration:
        start = self.take("let").span.start
        name = self.name("binding name")
        self.take(":")
        annotation = self.parse_annotation()
        self.take("=")
        value = self.parse_expression()
        effects, end = self.parse_effects()
        return LetDeclaration(
            name.value, name.span, annotation, value, effects, Span(start, end),
        )

    def parse_scientific(self, kind: str) -> ScientificDeclaration:
        start = self.take(kind).span.start
        name = self.name(f"{kind} name")
        self.take(":")
        annotation = self.parse_annotation()
        self.take("=")
        value = self.parse_expression()
        effects, end = self.parse_effects()
        semicolon = self.take(";")
        return ScientificDeclaration(
            kind, name.value, name.span, annotation, value, effects,
            Span(start, semicolon.span.end),
        )

    def parse_function(self) -> FunctionDeclaration:
        start = self.take("fn").span.start
        name = self.name("function name")
        self.take("(")
        parameters: list[Parameter] = []
        parameter_names: set[str] = set()
        if not self.at(")"):
            while True:
                if len(parameters) >= self.limits.max_parameters:
                    self.error("RESOURCE_LIMIT", "parameter budget exceeded")
                parameter_start = self.token.span.start
                parameter = self.name("parameter name")
                if parameter.value in parameter_names:
                    self.error("DUPLICATE_DECLARATION", f"duplicate parameter {parameter.value!r}", parameter)
                parameter_names.add(parameter.value)
                self.take(":")
                annotation = self.parse_annotation()
                parameters.append(Parameter(
                    parameter.value, parameter.span, annotation,
                    Span(parameter_start, annotation.span.end),
                ))
                if not self.at(","):
                    break
                self.take(",")
        self.take(")")
        self.take("->")
        return_annotation = self.parse_annotation()
        effects, _ = self.parse_effects()
        body_start = self.take("{").span.start
        statements: list[LetDeclaration] = []
        local_names = set(parameter_names)
        while self.at("let"):
            statement = self.parse_let()
            end = self.take(";").span.end
            statement = LetDeclaration(
                statement.name, statement.name_span, statement.annotation,
                statement.value, statement.effects, Span(statement.span.start, end),
            )
            if statement.name in local_names:
                self.error(
                    "DUPLICATE_DECLARATION", f"duplicate local binding {statement.name!r}",
                    Token("IDENT", statement.name, statement.name_span),
                )
            local_names.add(statement.name)
            statements.append(statement)
        if self.at("}"):
            self.error("SOURCE_SYNTAX", "function body requires a result expression")
        result = self.parse_expression()
        end = self.take("}").span.end
        body = FunctionBody(tuple(statements), result, Span(body_start, end))
        return FunctionDeclaration(
            name.value, name.span, tuple(parameters), return_annotation,
            effects, body, Span(start, end),
        )

    def parse_effects(self) -> tuple[tuple[Effect, ...], Position]:
        self.take("with")
        self.take("{")
        effects: list[Effect] = []
        names: set[str] = set()
        if self.at("}"):
            self.error("SOURCE_SYNTAX", "effect set must be explicit and nonempty")
        while True:
            if len(effects) >= self.limits.max_effects:
                self.error("RESOURCE_LIMIT", "effect budget exceeded")
            token = self.name("effect name")
            if token.value not in EFFECT_NAMES:
                self.error("UNKNOWN_EFFECT", f"unknown effect {token.value!r}", token)
            if token.value in names:
                self.error("DUPLICATE_DECLARATION", f"duplicate effect {token.value!r}", token)
            if token.value == "pure" and (names or not self.at("}")):
                self.error("INVALID_EFFECT", "pure must be the only effect", token)
            if "pure" in names:
                self.error("INVALID_EFFECT", "pure must be the only effect", token)
            names.add(token.value)
            effects.append(Effect(token.value, token.span))
            if not self.at(","):
                break
            self.take(",")
        end = self.take("}").span.end
        return tuple(effects), end

    def parse_annotation(self) -> Annotation:
        self.nested()
        try:
            if self.at("Real"):
                token = self.take("Real")
                return RealAnnotation(token.span)
            if self.at("Bool"):
                token = self.take("Bool")
                return BoolAnnotation(token.span)
            if self.at("Quantity"):
                start = self.take("Quantity").span.start
                self.take("<")
                unit = self.take(kind="STRING")
                value = _decode_string(unit, self.data.sha256, self.limits)
                if not value or not value.isascii() or any(not 0x20 <= ord(c) < 0x7F for c in value):
                    self.error(
                        "INVALID_UNIT", "quantity unit must be nonempty printable ASCII", unit,
                    )
                end = self.take(">").span.end
                return QuantityAnnotation(value, unit.span, Span(start, end))
            if self.at("Interval") or self.at("Array"):
                constructor = self.take()
                start = constructor.span.start
                self.take("<")
                element = self.parse_annotation()
                end = self.take(">").span.end
                cls = IntervalAnnotation if constructor.value == "Interval" else ArrayAnnotation
                return cls(element, Span(start, end))
            self.error("SOURCE_SYNTAX", "expected Real, Bool, Quantity, Interval, or Array annotation")
        finally:
            self.depth -= 1

    def parse_expression(self) -> Expr:
        self.nested()
        try:
            return self.parse_if()
        finally:
            self.depth -= 1

    def parse_if(self) -> Expr:
        if not self.at("if"):
            return self.parse_comparison()
        start = self.take("if").span.start
        condition = self.parse_expression()
        self.take("then")
        then_expression = self.parse_expression()
        self.take("else")
        else_expression = self.parse_expression()
        return IfExpr(condition, then_expression, else_expression, Span(start, else_expression.span.end))

    def parse_comparison(self) -> Expr:
        left = self.parse_additive()
        if self.token.value not in {"==", "!=", "<", "<=", ">", ">="}:
            return left
        operator = self.take().value
        right = self.parse_additive()
        if self.token.value in {"==", "!=", "<", "<=", ">", ">="}:
            self.error("SOURCE_SYNTAX", "comparison operators are non-associative; add parentheses")
        return BinaryExpr(operator, left, right, Span(left.span.start, right.span.end))

    def parse_additive(self) -> Expr:
        left = self.parse_multiplicative()
        while self.token.value in {"+", "-"}:
            operator = self.take().value
            right = self.parse_multiplicative()
            left = BinaryExpr(operator, left, right, Span(left.span.start, right.span.end))
        return left

    def parse_multiplicative(self) -> Expr:
        left = self.parse_unary()
        while self.token.value in {"*", "/"}:
            operator = self.take().value
            right = self.parse_unary()
            left = BinaryExpr(operator, left, right, Span(left.span.start, right.span.end))
        return left

    def parse_unary(self) -> Expr:
        if self.token.value in {"+", "-"}:
            token = self.take()
            self.nested()
            try:
                operand = self.parse_unary()
            finally:
                self.depth -= 1
            return UnaryExpr(token.value, operand, Span(token.span.start, operand.span.end))
        return self.parse_power()

    def parse_power(self) -> Expr:
        left = self.parse_primary()
        if not self.at("^"):
            return left
        self.take("^")
        self.nested()
        try:
            right = self.parse_unary()
        finally:
            self.depth -= 1
        return BinaryExpr("^", left, right, Span(left.span.start, right.span.end))

    def parse_qualified_call(self) -> QualifiedCallExpr:
        first = self.name("qualified module path component")
        path = [first.value]
        path_start = first.span.start
        path_end = first.span.end
        while self.at("."):
            self.take(".")
            component = self.name("qualified module path component")
            path.append(component.value)
            path_end = component.span.end
        self.take("version")
        version = self.take(kind="STRING")
        value = _decode_string(version, self.data.sha256, self.limits)
        if not value:
            self.error("SOURCE_SYNTAX", "qualified call version must not be empty", version)
        self.take("::")
        function_token = self.name("qualified function name")
        function = NameExpr(function_token.value, function_token.span)
        reference = QualifiedReference(
            tuple(path), Span(path_start, path_end), value, version.span, function,
            Span(path_start, function.span.end),
        )
        self.take("(")
        arguments: list[Expr] = []
        if not self.at(")"):
            while True:
                if len(arguments) >= self.limits.max_arguments:
                    self.error("RESOURCE_LIMIT", "argument budget exceeded")
                arguments.append(self.parse_expression())
                if not self.at(","):
                    break
                self.take(",")
        end = self.take(")").span.end
        return QualifiedCallExpr(reference, tuple(arguments), Span(path_start, end))

    def parse_primary(self) -> Expr:
        token = self.token
        if token.kind in {"INTEGER", "RATIONAL"}:
            self.take()
            parts = token.value.split("/")
            for digits in parts:
                if len(digits) > self.limits.max_integer_digits:
                    self.error("INTEGER_LIMIT", "integer digit budget exceeded", token)
            if token.kind == "INTEGER":
                return IntegerLiteral(int(token.value), token.span)
            numerator, denominator = (int(part) for part in parts)
            divisor = math.gcd(numerator, denominator)
            return RationalLiteral(numerator // divisor, denominator // divisor, token.span)
        if token.kind == "STRING":
            self.take()
            return StringLiteral(_decode_string(token, self.data.sha256, self.limits), token.span)
        if token.value in {"true", "false"}:
            self.take()
            return BooleanLiteral(token.value == "true", token.span)
        if token.kind == "IDENT":
            if self.tokens[self.index + 1].value in {".", "version"}:
                return self.parse_qualified_call()
            name = self.take(kind="IDENT")
            reference = NameExpr(name.value, name.span)
            if name.value == ITERATION_INTRINSIC and self.at("("):
                self.take("(")
                function_token = self.take(kind="IDENT")
                function = NameExpr(function_token.value, function_token.span)
                self.take(",")
                count_token = self.take(kind="INTEGER")
                if len(count_token.value) > self.limits.max_integer_digits:
                    self.error("INTEGER_LIMIT", "integer digit budget exceeded", count_token)
                count = IntegerLiteral(int(count_token.value), count_token.span)
                self.take(",")
                initial_token = self.take(kind="IDENT")
                initial = NameExpr(initial_token.value, initial_token.span)
                end = self.take(")").span.end
                return IterateExpr(
                    function, count, initial, name.span, Span(name.span.start, end),
                )
            if not self.at("("):
                return reference
            self.take("(")
            arguments: list[Expr] = []
            if not self.at(")"):
                while True:
                    if len(arguments) >= self.limits.max_arguments:
                        self.error("RESOURCE_LIMIT", "argument budget exceeded")
                    arguments.append(self.parse_expression())
                    if not self.at(","):
                        break
                    self.take(",")
            end = self.take(")").span.end
            return CallExpr(reference, tuple(arguments), Span(name.span.start, end))
        if self.at("("):
            start = self.take("(").span.start
            expression = self.parse_expression()
            end = self.take(")").span.end
            return GroupExpr(expression, Span(start, end))
        self.error("SOURCE_SYNTAX", f"expected expression, found {token.value!r}")


class _Resolver:
    """Resolve lexical names without assigning types or executing intrinsics."""

    def __init__(self, module: Module):
        self.module = module
        self.globals = {declaration.name for declaration in module.declarations}

    def fail(self, name: NameExpr) -> None:
        raise ParseError(
            "UNKNOWN_DECLARATION", f"unknown declaration {name.name!r}",
            name.span, self.module.source.sha256,
        )

    def run(self) -> None:
        for declaration in self.module.declarations:
            if isinstance(declaration, FunctionDeclaration):
                local = {parameter.name for parameter in declaration.parameters}
                for statement in declaration.body.statements:
                    self.expression(statement.value, local)
                    local.add(statement.name)
                self.expression(declaration.body.result, local)
            else:
                self.expression(declaration.value, set())

    def expression(self, expression: Expr, local: set[str]) -> None:
        if isinstance(expression, NameExpr):
            if expression.name not in local and expression.name not in self.globals:
                self.fail(expression)
        elif isinstance(expression, GroupExpr):
            self.expression(expression.expression, local)
        elif isinstance(expression, UnaryExpr):
            self.expression(expression.operand, local)
        elif isinstance(expression, BinaryExpr):
            self.expression(expression.left, local)
            self.expression(expression.right, local)
        elif isinstance(expression, CallExpr):
            if (expression.callee.name not in local and expression.callee.name not in self.globals
                    and expression.callee.name not in INTRINSIC_NAMES):
                self.fail(expression.callee)
            for argument in expression.arguments:
                self.expression(argument, local)
        elif isinstance(expression, QualifiedCallExpr):
            reference = expression.callee
            same_path = [item for item in self.module.imports if item.path == reference.path]
            if not same_path:
                raise ParseError(
                    "UNPINNED_QUALIFIED_CALL",
                    f"qualified call {reference.qualified_name!r} has no source import",
                    reference.span, self.module.source.sha256,
                )
            exact = [item for item in same_path if item.version == reference.version]
            if not exact:
                raise ParseError(
                    "IMPORT_VERSION_MISMATCH",
                    f"qualified call {reference.qualified_name!r} does not match its import",
                    reference.version_span, self.module.source.sha256,
                )
            if len(exact) != 1:
                raise ParseError(
                    "AMBIGUOUS_IMPORT", f"duplicate import for {reference.qualified_name!r}",
                    reference.span, self.module.source.sha256,
                )
            for argument in expression.arguments:
                self.expression(argument, local)
        elif isinstance(expression, IterateExpr):
            self.expression(expression.function, local)
            self.expression(expression.initial, local)
        elif isinstance(expression, IfExpr):
            self.expression(expression.condition, local)
            self.expression(expression.then_expression, local)
            self.expression(expression.else_expression, local)


def parse_module(source: str | bytes, *, limits: Limits | None = None) -> Module:
    """Parse and name-resolve one bounded module, preserving its exact bytes."""

    budgets = DEFAULT_LIMITS if limits is None else limits
    if type(budgets) is not Limits:
        raise TypeError("limits must be a Limits instance")
    data = _Input(source)
    if len(data.raw) > budgets.max_source_bytes:
        start = data.position()
        raise ParseError(
            "BYTE_LIMIT", "source byte budget exceeded", Span(start, start), data.sha256,
        )
    return Parser(data, budgets).parse()


def parse(source: str | bytes, *, limits: Limits | None = None) -> Module:
    """Short alias for :func:`parse_module`."""

    return parse_module(source, limits=limits)


def _format_annotation(annotation: Annotation) -> str:
    if isinstance(annotation, RealAnnotation):
        return "Real"
    if isinstance(annotation, BoolAnnotation):
        return "Bool"
    if isinstance(annotation, QuantityAnnotation):
        return f"Quantity<{_quote(annotation.unit)}>"
    if isinstance(annotation, IntervalAnnotation):
        return f"Interval<{_format_annotation(annotation.element)}>"
    if isinstance(annotation, ArrayAnnotation):
        return f"Array<{_format_annotation(annotation.element)}>"
    raise TypeError(f"unknown annotation {type(annotation).__name__}")


def _quote(value: str) -> str:
    return json.dumps(value, ensure_ascii=False, separators=(",", ":"))


def _format_effects(effects: tuple[Effect, ...]) -> str:
    return "with { " + ", ".join(effect.name for effect in effects) + " }"


_PRECEDENCE = {
    "==": 2, "!=": 2, "<": 2, "<=": 2, ">": 2, ">=": 2,
    "+": 3, "-": 3, "*": 4, "/": 4, "^": 6,
}


def _format_expr(expression: Expr, minimum_precedence: int = 0) -> str:
    if isinstance(expression, IntegerLiteral):
        return str(expression.value)
    if isinstance(expression, RationalLiteral):
        return f"{expression.numerator}/{expression.denominator}"
    if isinstance(expression, StringLiteral):
        return _quote(expression.value)
    if isinstance(expression, BooleanLiteral):
        return "true" if expression.value else "false"
    if isinstance(expression, NameExpr):
        return expression.name
    if isinstance(expression, GroupExpr):
        return f"({_format_expr(expression.expression)})"
    if isinstance(expression, CallExpr):
        arguments = ", ".join(_format_expr(argument) for argument in expression.arguments)
        return f"{expression.callee.name}({arguments})"
    if isinstance(expression, QualifiedCallExpr):
        reference = expression.callee
        arguments = ", ".join(_format_expr(argument) for argument in expression.arguments)
        return (
            f"{'.'.join(reference.path)} version {_quote(reference.version)}"
            f"::{reference.function.name}({arguments})"
        )
    if isinstance(expression, IterateExpr):
        return (
            f"iterate({expression.function.name}, {expression.count.value}, "
            f"{expression.initial.name})"
        )
    if isinstance(expression, UnaryExpr):
        text = expression.operator + _format_expr(expression.operand, 5)
        return f"({text})" if 5 < minimum_precedence else text
    if isinstance(expression, BinaryExpr):
        precedence = _PRECEDENCE[expression.operator]
        if expression.operator == "^":
            left_minimum, right_minimum = precedence + 1, precedence
        elif precedence in {2, 3, 4}:
            left_minimum, right_minimum = precedence, precedence + 1
        else:
            raise ValueError(f"unknown operator {expression.operator}")
        text = (
            _format_expr(expression.left, left_minimum) + f" {expression.operator} "
            + _format_expr(expression.right, right_minimum)
        )
        return f"({text})" if precedence < minimum_precedence else text
    if isinstance(expression, IfExpr):
        text = (
            f"if {_format_expr(expression.condition)} then "
            f"{_format_expr(expression.then_expression)} else "
            f"{_format_expr(expression.else_expression)}"
        )
        return f"({text})" if minimum_precedence > 1 else text
    raise TypeError(f"unknown expression {type(expression).__name__}")


def _format_let(declaration: LetDeclaration, indent: str = "") -> str:
    return (
        f"{indent}let {declaration.name}: {_format_annotation(declaration.annotation)} = "
        f"{_format_expr(declaration.value)} {_format_effects(declaration.effects)};"
    )


def _format_declaration(declaration: Declaration) -> str:
    if isinstance(declaration, LetDeclaration):
        return _format_let(declaration)
    if isinstance(declaration, ScientificDeclaration):
        return (
            f"{declaration.kind} {declaration.name}: {_format_annotation(declaration.annotation)} = "
            f"{_format_expr(declaration.value)} {_format_effects(declaration.effects)};"
        )
    if isinstance(declaration, FunctionDeclaration):
        parameters = ", ".join(
            f"{parameter.name}: {_format_annotation(parameter.annotation)}"
            for parameter in declaration.parameters
        )
        lines = [
            f"fn {declaration.name}({parameters}) -> "
            f"{_format_annotation(declaration.return_annotation)} "
            f"{_format_effects(declaration.effects)} {{"
        ]
        lines.extend(_format_let(statement, "    ") for statement in declaration.body.statements)
        lines.append(f"    {_format_expr(declaration.body.result)}")
        lines.append("}")
        return "\n".join(lines)
    raise TypeError(f"unknown declaration {type(declaration).__name__}")


def format_module(module: Module) -> str:
    """Render one deterministic, reparsable module; comments are not retained."""

    if type(module) is not Module:
        raise TypeError("module must be a parsed Module")
    lines = [
        f'language "{module.language_version}";',
        f"module {'.'.join(module.module.path)} version {_quote(module.module.version)};",
    ]
    lines.extend(
        f"import {'.'.join(item.path)} version {_quote(item.version)};"
        for item in module.imports
    )
    if module.declarations:
        lines.append("")
        lines.extend("\n\n".join(_format_declaration(item) for item in module.declarations).splitlines())
    return "\n".join(lines) + "\n"


def format_source(source: str | bytes, *, limits: Limits | None = None) -> str:
    return format_module(parse_module(source, limits=limits))
