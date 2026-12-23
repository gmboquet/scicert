"""Bounded recursive-descent parser for the SciCert 1.0 source grammar.

Parsing preserves syntax and source identity; it grants no type, execution,
proof, or scientific authority. All offsets are UTF-8 byte offsets. Numbers
remain exact source lexemes until the typed arithmetic stage.
"""
from __future__ import annotations

from contextlib import contextmanager
from dataclasses import dataclass
import json
import re

from .ast import LanguageError, Module, Node, Span


SCIENTIFIC_KINDS = frozenset({
    "model", "dataset", "observation", "distribution", "coupling", "experiment",
    "inference", "validation", "claim", "assurance", "submission", "study", "question", "component",
})
# These words introduce a construct in a specific grammar position. In
# ordinary declarations and expressions they can also name a value.
_CONTEXTUAL_NAMES = frozenset({
    "model", "observation", "limit", "question", "coupling", "state",
    "component", "investigation", "only",
})
KEYWORDS = (SCIENTIFIC_KINDS | frozenset({
    "language", "module", "version", "import", "as", "input", "type", "record",
    "enum", "fn", "foreign", "with", "let", "var", "return", "if", "then", "else",
    "for", "in", "while", "limit", "parallel", "collect", "emit", "break",
    "continue", "match", "true", "false", "and", "or", "not", "parameter",
    "state", "output", "equation", "constraint",
})) - _CONTEXTUAL_NAMES
EFFECTS = frozenset({"pure", "read", "random", "solver", "service", "interact", "write"})
NUMBER = re.compile(r'(?:0|[1-9][0-9]*)(?:\.[0-9]+)?(?:[eE][+-]?(?:0|[1-9][0-9]*))?')
IDENTIFIER = re.compile(r'[A-Za-z_][A-Za-z_0-9]*')
UNSIGNED = re.compile(r'(?:0|[1-9][0-9]*)\Z')
OPERATORS = (":=", "->", "=>", "==", "!=", "<=", ">=")
PUNCTUATION = frozenset('{}[]();:,.=+-*/^<>')


@dataclass(frozen=True)
class Limits:
    max_source_bytes: int = 1_000_000
    max_tokens: int = 100_000
    max_depth: int = 64
    max_numeric_digits: int = 128
    max_decimal_exponent: int = 4_096
    max_string_bytes: int = 65_536
    max_declarations: int = 4_096

    def __post_init__(self):
        for name, value in vars(self).items():
            if type(value) is not int or value <= 0:
                raise ValueError(f"{name} must be a positive integer")


DEFAULT_LIMITS = Limits()


@dataclass(frozen=True)
class Token:
    kind: str
    text: str
    value: str
    span: Span


def _source_bytes(source: bytes | str, limits: Limits) -> tuple[bytes, str]:
    if type(source) is str:
        try:
            raw = source.encode("utf-8", "strict")
        except UnicodeError as error:
            raise LanguageError("SOURCE_UNICODE", "source must contain Unicode scalars") from error
    elif type(source) is bytes:
        raw = source
    else:
        raise TypeError("source must be bytes or str")
    if len(raw) > limits.max_source_bytes:
        raise LanguageError("SOURCE_RESOURCE_LIMIT", "source byte limit exceeded")
    try:
        text = raw.decode("utf-8", "strict")
    except UnicodeError as error:
        raise LanguageError("SOURCE_UNICODE", "source must be valid UTF-8") from error
    if text.startswith("\ufeff"):
        raise LanguageError("SOURCE_BOM", "a byte order mark is not permitted")
    return raw, text


def tokenize(source: bytes | str, limits: Limits = DEFAULT_LIMITS) -> tuple[bytes, tuple[Token, ...]]:
    raw, text = _source_bytes(source, limits)
    # This single linear map avoids quadratic byte-offset reconstruction.
    offsets = [0]
    for char in text:
        offsets.append(offsets[-1] + len(char.encode("utf-8")))
    tokens = []
    pos, line, column = 0, 1, 1
    while pos < len(text):
        start, start_line, start_column = pos, line, column
        char = text[pos]
        if char == "\r":
            if pos + 1 >= len(text) or text[pos + 1] != "\n":
                raise LanguageError("SOURCE_NEWLINE", "bare CR is not permitted", Span(offsets[pos], offsets[pos + 1], line, column))
            pos += 2
            line, column = line + 1, 1
            continue
        if char == "\n":
            pos += 1
            line, column = line + 1, 1
            continue
        if char in " \t":
            pos += 1
            column += 1
            continue
        if char == "#" or text.startswith("//", pos):
            while pos < len(text) and text[pos] not in "\r\n":
                pos += 1
            column += pos - start
            continue
        if char == '"':
            pos += 1
            while pos < len(text):
                if text[pos] == '"':
                    pos += 1
                    break
                if ord(text[pos]) < 32 or ord(text[pos]) == 127:
                    raise LanguageError("STRING_CONTROL", "unescaped control in string", Span(offsets[pos], offsets[pos + 1], line, column + pos - start))
                if text[pos] == "\\":
                    pos += 1
                    if pos >= len(text):
                        break
                    # json.loads validates escape spelling and surrogate pairing below.
                    if text[pos] in "\r\n" or ord(text[pos]) < 32:
                        raise LanguageError("STRING_ESCAPE", "invalid string escape", Span(offsets[start], offsets[pos + 1], line, column))
                pos += 1
            else:
                raise LanguageError("STRING_UNTERMINATED", "unterminated string", Span(offsets[start], offsets[pos], line, column))
            lexeme = text[start:pos]
            if offsets[pos] - offsets[start] > limits.max_string_bytes:
                raise LanguageError("STRING_RESOURCE_LIMIT", "string byte limit exceeded", Span(offsets[start], offsets[pos], line, column))
            try:
                value = json.loads(lexeme)
                value.encode("utf-8", "strict")
            except (ValueError, UnicodeError) as error:
                raise LanguageError("STRING_ESCAPE", "invalid escape or unpaired surrogate", Span(offsets[start], offsets[pos], line, column)) from error
            kind = "string"
        elif "0" <= char <= "9":
            match = NUMBER.match(text, pos)
            pos = match.end()
            lexeme = text[start:pos]
            if sum(c.isdigit() for c in lexeme) > limits.max_numeric_digits:
                raise LanguageError("NUMBER_RESOURCE_LIMIT", "numeric digit limit exceeded", Span(offsets[start], offsets[pos], line, column))
            exponent = re.search(r'[eE][+-]?([0-9]+)\Z', lexeme)
            if exponent:
                magnitude = 0
                for digit in exponent.group(1):
                    magnitude = magnitude * 10 + ord(digit) - ord("0")
                    if magnitude > limits.max_decimal_exponent:
                        span = Span(offsets[start], offsets[pos], line, column)
                        raise LanguageError("NUMBER_RESOURCE_LIMIT", "decimal exponent limit exceeded", span)
            if pos < len(text) and (text[pos].isalnum() or text[pos] == "_"):
                raise LanguageError("NUMBER_SYNTAX", "invalid numeric literal or missing token separator", Span(offsets[start], offsets[pos + 1], line, column))
            kind, value = "number", lexeme
        elif IDENTIFIER.match(text, pos):
            match = IDENTIFIER.match(text, pos)
            pos = match.end()
            lexeme = text[start:pos]
            kind, value = ("keyword" if lexeme in KEYWORDS else "identifier"), lexeme
        else:
            operator = next((op for op in OPERATORS if text.startswith(op, pos)), None)
            if operator is not None:
                pos += len(operator)
                lexeme = operator
            elif char in PUNCTUATION:
                pos += 1
                lexeme = char
            else:
                raise LanguageError("SOURCE_CHARACTER", "unexpected source character", Span(offsets[pos], offsets[pos + 1], line, column))
            kind, value = "punctuation", lexeme
        tokens.append(Token(kind, lexeme, value, Span(offsets[start], offsets[pos], start_line, start_column)))
        if len(tokens) > limits.max_tokens:
            raise LanguageError("TOKEN_RESOURCE_LIMIT", "token limit exceeded", tokens[-1].span)
        column += pos - start
    tokens.append(Token("eof", "", "", Span(len(raw), len(raw), line, column)))
    return raw, tuple(tokens)


class Parser:
    def __init__(self, source: bytes | str, limits: Limits = DEFAULT_LIMITS):
        self.raw, self.tokens = tokenize(source, limits)
        self.limits, self.index, self.depth = limits, 0, 0
        self.heights = {}
        self.question_expansion_bytes = 0

    @property
    def current(self):
        return self.tokens[self.index]

    def at(self, value):
        return self.current.text == value

    def peek(self, distance=1):
        return self.tokens[min(self.index + distance, len(self.tokens) - 1)]

    def take(self, value=None, kind=None):
        token = self.current
        if (value is not None and token.text != value) or (kind is not None and token.kind != kind):
            self.fail(f"expected {value or kind!r}, found {token.text or 'end of source'!r}")
        if token.kind == "eof":
            self.fail("unexpected end of source")
        self.index += 1
        return token

    def accept(self, value):
        if self.at(value):
            return self.take()
        return None

    def fail(self, message, code="SOURCE_SYNTAX", token=None):
        raise LanguageError(code, message, (token or self.current).span)

    def identifier(self):
        return self.take(kind="identifier").text

    def field_name(self):
        if self.current.kind not in {"identifier", "keyword"}:
            self.fail("expected field name")
        return self.take().text

    def qualified_name(self, *, module_path=False):
        # The versioned module path admits these contextual namespace names.
        names = [self.identifier()]
        while self.accept("."):
            if module_path and self.current.text in {"study", "submission"}:
                names.append(self.take().text)
            else:
                names.append(self.identifier())
        return ".".join(names)

    def node(self, kind, start, **fields):
        span = start.span if isinstance(start, (Node, Token)) else start
        end = self.tokens[self.index - 1].span.end if self.index else span.end
        def height(value):
            if isinstance(value, Node):
                return self.heights.get(id(value), 1)
            if isinstance(value, (tuple, list)):
                return max((height(v) for v in value), default=0)
            return 0
        depth = 1 + max((height(v) for v in fields.values()), default=0)
        if depth > self.limits.max_depth:
            raise LanguageError("DEPTH_RESOURCE_LIMIT", "syntax tree depth limit exceeded", span)
        node = Node(kind, fields, Span(span.start, end, span.line, span.column))
        self.heights[id(node)] = depth
        return node

    @contextmanager
    def nested(self):
        self.depth += 1
        if self.depth > self.limits.max_depth:
            self.depth -= 1
            self.fail("source nesting limit exceeded", "DEPTH_RESOURCE_LIMIT")
        try:
            yield
        finally:
            self.depth -= 1

    def parse(self):
        self.take("language")
        language = self.take(kind="string").value
        self.take(";")
        self.take("module")
        name = self.qualified_name(module_path=True)
        self.take("version")
        version = self.take(kind="string").value
        self.take(";")
        declarations = []
        while self.current.kind != "eof":
            if len(declarations) >= self.limits.max_declarations:
                self.fail("declaration limit exceeded", "DECLARATION_RESOURCE_LIMIT")
            declarations.append(self.declaration())
        return Module(self.raw, name, version, tuple(declarations), language)

    def declaration(self):
        start = self.current
        if self.accept("import"):
            name = self.qualified_name(module_path=True)
            self.take("version")
            version = self.take(kind="string").value
            alias = self.identifier() if self.accept("as") else None
            selection = {}
            if self.accept("only"):
                self.take("[")
                exports, seen = [], set()
                while True:
                    token = self.current
                    exported = self.take("and").text if self.at("and") else self.identifier()
                    if exported in seen:
                        self.fail("duplicate selective import export", "MODULE_DUPLICATE_SELECTION", token)
                    exports.append(exported)
                    seen.add(exported)
                    if not self.accept(","):
                        break
                self.take("]")
                selection["only"] = tuple(exports)
            self.take(";")
            return self.node("import", start, name=name, version=version, alias=alias, **selection)
        if self.accept("input"):
            name = self.identifier()
            self.take(":")
            annotation = self.type()
            self.take(";")
            return self.node("input", start, name=name, type=annotation)
        if self.accept("type"):
            name = self.identifier()
            generics = self.generics()
            self.take("=")
            annotation = self.type()
            self.take(";")
            return self.node("type_alias", start, name=name, generics=generics, type=annotation)
        if self.accept("record"):
            name = self.identifier()
            generics = self.generics()
            self.take("{")
            members = []
            while not self.at("}"):
                members.append(self.parameter(record_field=True))
                self.take(";")
            self.take("}")
            return self.node("record", start, name=name, generics=generics, members=members)
        if self.accept("enum"):
            name = self.identifier()
            generics = self.generics()
            self.take("{")
            cases = []
            while not self.at("}"):
                case_start = self.current
                case_name = self.identifier()
                types = []
                if self.accept("("):
                    types.append(self.type())
                    while self.accept(","):
                        types.append(self.type())
                    self.take(")")
                if not self.accept(","):
                    self.take(";")
                cases.append(self.node("case", case_start, name=case_name, types=types))
            if not cases:
                self.fail("an enum requires at least one case")
            self.take("}")
            return self.node("enum", start, name=name, generics=generics, cases=cases)
        if self.at("fn"):
            return self.function()
        if self.accept("foreign"):
            self.take("fn")
            name = self.identifier()
            parameters = self.parameters()
            self.take("->")
            result = self.type()
            effects = self.effects(required=True)
            self.take("=")
            binding = self.qualified_name()
            self.take(";")
            return self.node("foreign", start, name=name, parameters=parameters, result=result, effects=effects, binding=binding)
        if self.at("let"):
            return self.binding()
        if self.accept("component"):
            name = self.identifier()
            parameters = self.parameters()
            self.take("->")
            result = self.type()
            self.take("{")
            members = []
            while not self.at("}"):
                if len(members) >= self.limits.max_declarations:
                    self.fail("component property limit exceeded", "DECLARATION_RESOURCE_LIMIT")
                if self.peek().text != "=":
                    self.fail("expected a component property of the form name = expression;")
                members.append(self.scientific_member("component"))
            self.take("}")
            return self.node("scientific", start, category="component", name=name,
                             parameters=parameters, result=result, members=members)
        if self.accept("investigation"):
            binding = self.question_reference()
            self.take("for")
            target = self.question_reference()
            self.take("{")
            members = []
            while not self.at("}"):
                if len(members) >= self.limits.max_declarations:
                    self.fail("too many investigation members", "INVESTIGATION_LIMIT")
                ref = self.question_reference()
                typ = self.type() if self.accept(":") else None
                self.take("=")
                call = self.expression()
                if call.kind != "call":
                    self.fail("expected a scientific operation with named arguments", "INVESTIGATION_FORM", call)
                # An imported component may use its alias or full module path.
                # No computed receiver can select a scientific operation.
                base = call["callee"]
                while base.kind == "field":
                    base = base["value"]
                if base.kind != "name":
                    self.fail("expected a named scientific operation or component", "INVESTIGATION_FORM", call["callee"])
                self.take(";")
                members.append(self.node("investigation_member", ref, binding=ref, type=typ, value=call))
            if not members:
                self.fail("an investigation requires at least one declaration", "INVESTIGATION_FORM")
            self.take("}")
            return self.node("scientific", start, name=binding["name"], binding=binding,
                             category="investigation", target=target, members=members)
        if self.current.text in SCIENTIFIC_KINDS:
            category = self.take().text
            name = self.identifier()
            self.take("{")
            members = []
            member_count = 0
            while not self.at("}"):
                if category == "question":
                    item = self.question_member()
                    member_count += 1 + len(item.get("more", ()))
                    if member_count > self.limits.max_declarations:
                        self.fail("question member limit exceeded", "DECLARATION_RESOURCE_LIMIT", item)
                    members.append(item)
                else:
                    members.append(self.scientific_member(category))
            self.take("}")
            return self.node("scientific", start, name=name, category=category, members=members)
        self.fail("expected a module declaration")

    def generics(self):
        if not self.accept("<"):
            return ()
        parameters = [self.parameter()]
        while self.accept(","):
            parameters.append(self.parameter())
        self.take(">")
        return tuple(parameters)

    def parameter(self, *, record_field=False):
        start = self.current
        name = self.field_name() if record_field else self.identifier()
        self.take(":")
        annotation = self.type()
        return self.node("parameter", start, name=name, type=annotation)

    def parameters(self):
        self.take("(")
        parameters = []
        if not self.at(")"):
            parameters.append(self.parameter())
            while self.accept(","):
                parameters.append(self.parameter())
        self.take(")")
        return tuple(parameters)

    def type(self):
        with self.nested():
            start = self.current
            if self.accept("("):
                self.take("fn")
                self.take("(")
                parameters = []
                if not self.at(")"):
                    parameters.append(self.type())
                    while self.accept(","):
                        parameters.append(self.type())
                self.take(")")
                self.take("->")
                result = self.type()
                effects = self.effects()
                self.take(")")
                return self.node("function_type", start, parameters=parameters, result=result, effects=effects)
            name = self.qualified_name()
            args = []
            if self.accept("<"):
                args.append(self.type_argument())
                while self.accept(","):
                    args.append(self.type_argument())
                self.take(">")
            return self.node("type", start, name=name, args=args)

    def unsigned(self):
        token = self.take(kind="number")
        if not UNSIGNED.fullmatch(token.text):
            self.fail("expected an unsigned integer", token=token)
        return int(token.text)

    def type_argument(self):
        if self.current.kind == "string":
            return self.take().value
        if self.current.kind == "number":
            return self.unsigned()
        if self.accept("["):
            axes = [self.unsigned() if self.current.kind == "number" else self.qualified_name()]
            while self.accept(","):
                axes.append(self.unsigned() if self.current.kind == "number" else self.qualified_name())
            self.take("]")
            return tuple(axes)
        return self.type()

    def effects(self, required=False):
        if not self.accept("with"):
            if required:
                self.fail("foreign declaration requires an effect annotation")
            return ("pure",)
        self.take("{")
        effects = []
        while True:
            token = self.take(kind="identifier")
            if token.text not in EFFECTS:
                self.fail("unknown effect", "UNKNOWN_EFFECT", token)
            effects.append(token.text)
            if not self.accept(","):
                break
        self.take("}")
        return tuple(effects)

    def function(self, anonymous=False):
        start = self.take("fn")
        name = None
        if not anonymous:
            # This contextual spelling supports a qualified conjunction export;
            # other name positions keep their existing keyword rules.
            name = self.take("and").text if self.at("and") else self.identifier()
        generics = () if anonymous else self.generics()
        parameters = self.parameters()
        self.take("->")
        result = self.type()
        effects = self.effects()
        limit = None
        if self.accept("limit"):
            self.take("(")
            limit = self.expression()
            self.take(")")
        body = self.block()
        fields = dict(parameters=parameters, result=result, effects=effects, limit=limit, body=body)
        if anonymous:
            return self.node("lambda", start, **fields)
        return self.node("function", start, name=name, generics=generics, **fields)

    def question_reference(self):
        start = self.current
        return self.node("question_reference", start, name=self.identifier())

    def question_member(self):
        start = self.current
        role = start.text
        if role not in {"unknown", "assume", "constraint", "decision", "minimize", "maximize",
                        "alternative", "budget", "evidence", "distinguish", "revision", "progress"}:
            self.fail("expected a question member", "QUESTION_ROLE")
        self.take()
        fields = {"binding": self.question_reference(), "role": role}
        if role == "unknown":
            more = []
            while self.accept(","):
                more.append(self.question_reference())
            self.take(":")
            fields["type"] = self.type()
            if more:
                fields["more"] = more
                span = fields["type"].span
                self.question_expansion_bytes += len(more) * (span.end - span.start + 12)
                if self.question_expansion_bytes + len(self.raw) > self.limits.max_source_bytes:
                    self.fail("expanded question types exceed the source limit", "SOURCE_RESOURCE_LIMIT", start)
        else:
            if role == "evidence":
                self.take("via")
                if self.current.text not in {"deduction", "witness", "counterexample", "observation"}:
                    self.fail("expected deduction, witness, counterexample or observation", "QUESTION_ROUTE")
                fields["route"] = self.take().text
            if role in {"evidence", "distinguish"}:
                if self.accept("for"):
                    fields["target"] = self.question_reference()
            elif role in {"revision", "progress"}:
                self.take("using" if role == "revision" else "for")
                fields["target"] = self.question_reference()
            if role == "evidence" and self.accept("given"):
                premises = [self.question_reference()]
                while self.accept(","):
                    premises.append(self.question_reference())
                fields["given"] = premises
            if role == "distinguish":
                self.take("between")
                left = self.question_reference()
                self.take(",")
                fields["pair"] = (left, self.question_reference())
            else:
                self.take("=")
                if role == "budget":
                    if not UNSIGNED.fullmatch(self.current.text):
                        self.fail("expected an unsigned budget literal", "QUESTION_BUDGET")
                    fields["value"] = self.literal()
                else:
                    fields["value"] = self.expression()
        self.take(";")
        return self.node("question_member", start, **fields)

    def scientific_member(self, category):
        start = self.current
        # Keywords are valid field names, including `input = ...`.
        if self.peek().text == "=":
            name = self.field_name()
            self.take("=")
            value = self.expression()
            self.take(";")
            return self.node("property", start, name=name, value=value)
        if category != "model" and self.current.text in {
                "state", "parameter", "input", "output", "equation", "constraint"}:
            self.fail("model variables, equations and constraints require a model declaration", token=start)
        if self.current.text in {"state", "parameter", "input", "output"}:
            role = self.take().text
            name = self.identifier()
            self.take(":")
            annotation = self.type()
            value = None
            if role != "state" and self.accept("="):
                value = self.expression()
            self.take(";")
            return self.node("model_variable", start, name=name, role=role, type=annotation, value=value)
        if self.accept("equation"):
            name = self.identifier()
            self.take("=")
            left = self.sum()
            self.take("==")
            right = self.sum()
            self.take(";")
            return self.node("equation", start, name=name, left=left, right=right)
        if self.accept("constraint"):
            name = self.identifier()
            self.take("=")
            value = self.expression()
            self.take(";")
            return self.node("constraint", start, name=name, value=value)
        self.fail("expected scientific field, model variable, equation or constraint")

    def block(self):
        with self.nested():
            self.take("{")
            statements = []
            while not self.at("}"):
                statements.append(self.statement())
            self.take("}")
            return tuple(statements)

    def binding(self):
        start = self.take()
        name = self.identifier()
        annotation = self.type() if self.accept(":") else None
        self.take("=")
        value = self.expression()
        self.take(";")
        return self.node(start.text, start, name=name, type=annotation, value=value)

    def statement(self):
        start = self.current
        if self.at("let") or self.at("var"):
            return self.binding()
        if self.at("return") or self.at("emit"):
            kind = self.take().text
            value = self.expression()
            self.take(";")
            return self.node(kind, start, value=value)
        if self.at("break") or self.at("continue"):
            kind = self.take().text
            self.take(";")
            return self.node(kind, start)
        if self.accept("if"):
            guard_start = self.index
            parenthesized = self.accept("(") is not None
            condition = self.expression()
            if parenthesized:
                self.take(")")
                if not self.at("{"):
                    # The initial parenthesized expression can be one part
                    # of a guard, as in if (wet or dry) and stable { ... }.
                    self.index = guard_start
                    condition = self.expression()
            then = self.block()
            otherwise = ()
            if self.accept("else"):
                otherwise = (self.statement(),) if self.at("if") else self.block()
            return self.node("if", start, condition=condition, then=then, otherwise=otherwise)
        if self.accept("while"):
            self.take("(")
            condition = self.expression()
            self.take(")")
            self.take("limit")
            limit = self.expression()
            body = self.block()
            return self.node("while", start, condition=condition, limit=limit, body=body)
        parallel = bool(self.accept("parallel"))
        if parallel or self.at("for"):
            self.take("for")
            name = self.identifier()
            self.take("in")
            iterable = self.expression()
            collect = None
            if parallel or self.at("collect"):
                self.take("collect")
                collect = self.identifier()
            body = self.block()
            if collect is not None:
                kind = "parallel" if parallel else "scan"
                return self.node(kind, start, name=name, iterable=iterable, collect=collect, body=body)
            return self.node("for", start, name=name, iterable=iterable, body=body)
        if self.current.kind == "identifier" and self.peek().text == ":=":
            name = self.identifier()
            self.take(":=")
            value = self.expression()
            self.take(";")
            return self.node("assign", start, name=name, value=value)
        value = self.expression()
        self.take(";")
        return self.node("expression", start, value=value)

    def expression(self):
        with self.nested():
            start = self.current
            if self.accept("if"):
                condition = self.expression()
                self.take("then")
                then = self.expression()
                self.take("else")
                otherwise = self.expression()
                return self.node("conditional", start, condition=condition, then=then, otherwise=otherwise)
            if self.accept("match"):
                value = self.expression()
                self.take("{")
                arms = []
                while not self.at("}"):
                    arm_start = self.current
                    pattern = self.pattern()
                    self.take("=>")
                    result = self.expression()
                    if not self.accept(","):
                        self.take(";")
                    arms.append(self.node("arm", arm_start, pattern=pattern, value=result))
                if not arms:
                    self.fail("match requires at least one arm")
                self.take("}")
                return self.node("match", start, value=value, arms=arms)
            return self.disjunction()

    def pattern(self):
        start = self.current
        if self.accept("_"):
            return self.node("wildcard", start)
        if self.current.kind in {"number", "string"} or self.at("true") or self.at("false"):
            return self.literal()
        name = self.qualified_name()
        bindings = []
        if self.accept("("):
            bindings.append(self.identifier())
            while self.accept(","):
                bindings.append(self.identifier())
            self.take(")")
        return self.node("pattern", start, name=name, bindings=bindings)

    def chain(self, child, operators):
        value = child()
        while self.current.text in operators:
            op = self.take().text
            value = self.node("binary", value, op=op, left=value, right=child())
        return value

    def disjunction(self):
        return self.chain(self.conjunction, {"or"})

    def conjunction(self):
        return self.chain(self.negation, {"and"})

    def negation(self):
        if self.at("not"):
            with self.nested():
                start = self.take()
                return self.node("unary", start, op="not", operand=self.negation())
        return self.comparison()

    def comparison(self):
        left = self.sum()
        if self.current.text in {"==", "!=", "<", "<=", ">", ">="}:
            op = self.take().text
            return self.node("binary", left, op=op, left=left, right=self.sum())
        return left

    def sum(self):
        return self.chain(self.product, {"+", "-"})

    def product(self):
        return self.chain(self.unary, {"*", "/"})

    def unary(self):
        if self.current.text in {"+", "-"}:
            with self.nested():
                start = self.take()
                return self.node("unary", start, op=start.text, operand=self.unary())
        return self.power()

    def power(self):
        value = self.postfix()
        if self.accept("^"):
            with self.nested():
                return self.node("binary", value, op="^", left=value, right=self.unary())
        return value

    def postfix(self):
        value = self.primary()
        while True:
            if self.accept("("):
                arguments = []
                if not self.at(")"):
                    while True:
                        arg_start = self.current
                        name = None
                        if self.current.kind in {"identifier", "keyword"} and self.peek().text == "=":
                            name = self.field_name()
                            self.take("=")
                        arguments.append(self.node("argument", arg_start, name=name, value=self.expression()))
                        if not self.accept(","):
                            break
                self.take(")")
                value = self.node("call", value, callee=value, arguments=arguments)
            elif self.accept("."):
                value = self.node("field", value, value=value, name=self.field_name())
            elif self.accept("["):
                indices = [self.expression()]
                while self.accept(","):
                    indices.append(self.expression())
                self.take("]")
                value = self.node("index", value, value=value, indices=indices)
            else:
                return value

    def literal(self):
        start = self.current
        if start.kind == "number":
            self.take()
            return self.node("number", start, text=start.text)
        if start.kind == "string":
            self.take()
            return self.node("string", start, value=start.value)
        if start.text in {"true", "false"}:
            self.take()
            return self.node("bool", start, value=start.text == "true")
        self.fail("expected literal")

    def primary(self):
        start = self.current
        if start.kind == "number" and self.peek().text == "[":
            self.take()
            self.take("[")
            unit_start = self.index
            self.unit_expression()
            unit = "".join(t.text for t in self.tokens[unit_start:self.index])
            self.take("]")
            return self.node("quantity", start, text=start.text, unit=unit)
        if start.kind in {"number", "string"} or start.text in {"true", "false"}:
            return self.literal()
        if start.kind == "identifier":
            return self.node("name", start, name=self.identifier())
        if self.accept("["):
            items = []
            if not self.at("]"):
                items.append(self.expression())
                while self.accept(","):
                    items.append(self.expression())
            self.take("]")
            return self.node("array", start, items=items)
        if self.accept("{"):
            members = []
            if not self.at("}"):
                while True:
                    member_start = self.current
                    name = self.field_name()
                    self.take(":")
                    members.append(self.node("property", member_start, name=name, value=self.expression()))
                    if not self.accept(","):
                        break
            self.take("}")
            return self.node("record_value", start, members=members)
        if self.at("fn"):
            return self.function(anonymous=True)
        if self.accept("("):
            value = self.expression()
            self.take(")")
            # Grouping affects syntax but does not create an executable operation.
            grouped = Node(value.kind, value.fields, Span(start.span.start, self.tokens[self.index - 1].span.end, start.span.line, start.span.column))
            self.heights[id(grouped)] = self.heights.get(id(value), 1)
            return grouped
        self.fail("expected expression")

    def unit_expression(self):
        self.unit_factor()
        while self.current.text in {"*", "/"}:
            self.take()
            self.unit_factor()

    def unit_factor(self):
        if self.accept("("):
            with self.nested():
                self.unit_expression()
                self.take(")")
        elif self.at("1"):
            self.take()
        else:
            self.identifier()
        if self.accept("^"):
            if self.current.text in {"+", "-"}:
                self.take()
            self.unsigned()


def parse(source: bytes | str, limits: Limits = DEFAULT_LIMITS) -> Module:
    """Parse the complete draft grammar; semantic admission is a later stage."""
    try:
        return Parser(source, limits).parse()
    except RecursionError as error:
        # The host stack is an additional bound even with unusually large limits.
        raise LanguageError("DEPTH_RESOURCE_LIMIT", "host parser depth limit exceeded") from error
