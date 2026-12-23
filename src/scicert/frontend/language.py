"""Declarative authoring for the typed certificate DAG."""

from dataclasses import dataclass
import json
import re

from ..core.budget import Limits
from ..core.codec import decode
from ..core.errors import VerificationError, require
from ..core.graph import ATTACHMENT_FIELDS, REF_FIELDS, ObjectGraph
from ..core.schema import validate_bundle
from ..numerics.rational import rational
from ..sdk import Builder


LIMITS = Limits()
TOKEN = re.compile(
    r'(?P<space>\s+)|(?P<comment>\#[^\n]*)|(?P<string>"(?:[^"\\]|\\.)*")'
    r'|(?P<ratio>-?(?:0|[1-9][0-9]*)/[1-9][0-9]*)|(?P<integer>-?(?:0|[1-9][0-9]*))'
    r'|(?P<identifier>[A-Za-z_][A-Za-z0-9_.-]*)|(?P<punct>[@{}\[\]:,;=])'
)


@dataclass(frozen=True)
class Token:
    kind: str
    value: str
    line: int
    column: int

    @property
    def location(self):
        return f'{self.line}:{self.column}'


@dataclass(frozen=True)
class NamedReference:
    token: Token


@dataclass(frozen=True)
class Declaration:
    name: Token
    kind: str
    payload: dict
    start: Token
    end: Token

    @property
    def location(self):
        return {'line': self.name.line, 'column': self.name.column}

    @property
    def span(self):
        return {
            'start': {'line': self.start.line, 'column': self.start.column},
            'end': {'line': self.end.line, 'column': self.end.column + 1},
        }


def _source_text(source):
    try:
        if type(source) is bytes:
            require(len(source) <= LIMITS.bytes, 'BYTE_LIMIT')
            source = source.decode('utf-8')
        else:
            require(type(source) is str and len(source) <= LIMITS.bytes, 'BYTE_LIMIT')
            require(len(source.encode('utf-8')) <= LIMITS.bytes, 'BYTE_LIMIT')
    except UnicodeError as error:
        prefix = source[:error.start]
        if type(prefix) is bytes:
            prefix = prefix.decode('utf-8')
        lines = prefix.replace('\r\n', '\n').replace('\r', '\n').split('\n')
        raise VerificationError('UTF8_ERROR', 'Expected UTF-8 source', f'{len(lines)}:{len(lines[-1]) + 1}') from error
    return source.replace('\r\n', '\n').replace('\r', '\n')


def _decode_token(token):
    try:
        if token.kind == 'ratio':
            rational(token.value)
            return token.value
        return decode(token.value.encode('utf-8'))
    except VerificationError as error:
        raise VerificationError(error.code, error.message, token.location) from error


class Parser:
    def __init__(self, source):
        source = _source_text(source)
        self.tokens = []
        self.index = 0
        offset = 0
        line = column = 1
        while offset < len(source):
            match = TOKEN.match(source, offset)
            require(match is not None, 'SOURCE_SYNTAX', 'Unexpected character', f'{line}:{column}')
            text, kind = match.group(), match.lastgroup
            if kind not in ('space', 'comment'):
                require(len(self.tokens) < LIMITS.nodes - 1, 'RESOURCE_LIMIT', 'Source token budget exceeded',
                        f'{line}:{column}')
                self.tokens.append(Token(kind, text, line, column))
            newlines = text.count('\n')
            if newlines:
                line += newlines
                column = len(text.rsplit('\n', 1)[1]) + 1
            else:
                column += len(text)
            offset = match.end()
        self.tokens.append(Token('eof', '', line, column))

    @property
    def current(self):
        return self.tokens[self.index]

    def take(self, value=None, kind=None):
        token = self.current
        require((value is None or token.value == value) and (kind is None or token.kind == kind),
                'SOURCE_SYNTAX', f'Expected {value or kind}', token.location)
        self.index += 1
        return token

    def value(self, depth=0):
        token = self.current
        require(depth <= LIMITS.depth, 'DEPTH_LIMIT', 'Source value nesting exceeds the limit', token.location)
        if token.value == '@':
            self.take('@')
            return NamedReference(self.take(kind='identifier'))
        if token.value == '{':
            self.take('{')
            result = {}
            if self.current.value != '}':
                while True:
                    key_token = self.take(kind='string')
                    key = _decode_token(key_token)
                    require(key not in result, 'DUPLICATE_KEY', key, key_token.location)
                    self.take(':')
                    result[key] = self.value(depth + 1)
                    if self.current.value != ',':
                        break
                    self.take(',')
            self.take('}')
            return result
        if token.value == '[':
            self.take('[')
            result = []
            if self.current.value != ']':
                while True:
                    result.append(self.value(depth + 1))
                    if self.current.value != ',':
                        break
                    self.take(',')
            self.take(']')
            return result
        if token.kind in ('ratio', 'string', 'integer') or token.value in ('true', 'false', 'null'):
            return _decode_token(self.take())
        raise VerificationError('SOURCE_SYNTAX', 'Expected value', token.location)

    def parse(self):
        self.take('version')
        version = self.take(kind='string')
        require(_decode_token(version) == '0.2', 'UNSUPPORTED_SOURCE_VERSION', 'Expected version 0.2', version.location)
        self.take(';')
        declarations, roots = {}, []
        attachment_token = attachments = None
        while self.current.kind != 'eof':
            token = self.take(kind='identifier')
            if token.value == 'object':
                name = self.take(kind='identifier')
                require(name.value not in declarations, 'DUPLICATE_DECLARATION', name.value, name.location)
                self.take(':')
                kind = self.take(kind='identifier').value
                self.take('=')
                start = self.current
                payload = self.value()
                end = self.take(';')
                require(type(payload) is dict, 'SOURCE_PAYLOAD_TYPE', 'Object payload must be an object', start.location)
                declarations[name.value] = Declaration(name, kind, payload, token, end)
            elif token.value == 'root':
                roots.append(self.take(kind='identifier'))
                self.take(';')
            elif token.value == 'attachments':
                require(attachment_token is None, 'DUPLICATE_DECLARATION', token.value, token.location)
                self.take('=')
                attachment_token = self.current
                attachments = self.value()
                self.take(';')
                require(type(attachments) is list, 'SOURCE_PAYLOAD_TYPE', 'Expected an attachment array',
                        attachment_token.location)
            else:
                raise VerificationError('SOURCE_SYNTAX', 'Expected object, root or attachments', token.location)
        require(bool(roots), 'NO_ROOT', 'At least one root is required', self.current.location)
        return declarations, roots, attachment_token, attachments


def _named_references(value):
    if isinstance(value, NamedReference):
        yield value.token
    elif type(value) is dict:
        for child in value.values():
            yield from _named_references(child)
    elif type(value) is list:
        for child in value:
            yield from _named_references(child)


def elaborate(source):
    """Return canonical IR and source locations indexed by digest and declaration name."""
    declarations, roots, attachment_token, attachments = Parser(source).parse()
    builder = Builder()
    references, locations = {}, {}
    active = set()

    def materialize(value):
        if isinstance(value, NamedReference):
            return references[value.token.value]
        if type(value) is dict:
            result = {key: materialize(child) for key, child in value.items()}
            fields = set(result)
            if fields == REF_FIELDS:
                require(type(result['digest']) is str, 'SCHEMA_ERROR', 'Expected a string reference digest')
            elif fields == ATTACHMENT_FIELDS:
                require(type(result['sha256']) is str, 'SCHEMA_ERROR', 'Expected a string attachment digest')
            return result
        if type(value) is list:
            return [materialize(child) for child in value]
        return value

    for root in roots:
        pending = [(root, False)]
        while pending:
            token, leaving = pending.pop()
            name = token.value
            if leaving:
                declaration = declarations[name]
                try:
                    require(not {'self', 'kind'}.intersection(declaration.payload),
                            'SCHEMA_ERROR', 'Unexpected payload field')
                    ref = builder.put(declaration.kind, **materialize(declaration.payload))
                except VerificationError as error:
                    raise VerificationError(error.code, error.message, declaration.name.location) from error
                references[name] = ref
                locations[ref['digest']] = declaration
                active.remove(name)
            elif name not in references:
                require(name in declarations, 'UNKNOWN_DECLARATION', name, token.location)
                require(name not in active, 'DEPENDENCY_CYCLE', name, token.location)
                require(len(active) < LIMITS.graph_depth, 'RESOURCE_LIMIT', 'Source dependency depth exceeds the limit',
                        token.location)
                active.add(name)
                pending.append((token, True))
                children = list(_named_references(declarations[name].payload))
                pending.extend((child, False) for child in reversed(children))

    for name, declaration in declarations.items():
        require(name in references, 'UNUSED_DECLARATION', name, declaration.name.location)

    root_refs = [references[root.value] for root in roots]
    bundle = builder.bundle(root_refs)
    if attachments is not None:
        bundle['attachments'] = attachments
    try:
        graph = ObjectGraph(validate_bundle(bundle))
        for root_ref in root_refs:
            graph.order(root_ref)
    except VerificationError as error:
        token = None
        if error.code == 'SCHEMA_ERROR':
            path = error.path.split('/')
            if len(path) > 2 and path[1] == 'objects':
                token = locations[bundle['objects'][int(path[2])]['digest']].name
            elif path[1:2] == ['attachments']:
                token = attachment_token
        elif error.code in ('DUPLICATE_ATTACHMENT', 'ATTACHMENT_INVENTORY_MISMATCH'):
            token = attachment_token
        if token is not None:
            raise VerificationError(error.code, error.message, token.location) from error
        raise

    return {
        'bundle': bundle,
        'source_map': {key: declaration.location for key, declaration in locations.items()},
        'source_spans': {key: declaration.span for key, declaration in locations.items()},
        'source_declarations': {
            name: {
                'digest': references[name]['digest'],
                'location': declaration.location,
                'span': declaration.span,
            }
            for name, declaration in declarations.items()
        },
        'obligations': ['Mathematical rule replay and empirical qualification are separate verifier operations'],
    }


def pretty(bundle):
    graph = ObjectGraph(validate_bundle(bundle))
    graph.inventory_reachable(bundle['roots'])
    ordered = []
    seen = set()
    for root in sorted(bundle['roots'], key=lambda ref: ref['digest']):
        for key in graph.order(root):
            if key not in seen:
                seen.add(key)
                ordered.append(key)
    names = {key: f'o{index:05d}' for index, key in enumerate(ordered)}

    def render(value):
        if type(value) is dict:
            if set(value) == REF_FIELDS:
                return '@' + names[value['digest']]
            return '{' + ', '.join(json.dumps(key) + ': ' + render(child) for key, child in sorted(value.items())) + '}'
        if type(value) is list:
            return '[' + ', '.join(render(child) for child in value) + ']'
        return json.dumps(value, ensure_ascii=True, separators=(',', ':'))

    lines = ['version "0.2";', 'attachments = ' + render(bundle['attachments']) + ';']
    for key in ordered:
        obj = graph.objects[key]
        lines.append(f'object {names[key]} : {obj["kind"]} = {render(obj["payload"])};')
    lines.extend('root ' + names[ref['digest']] + ';' for ref in bundle['roots'])
    return '\n'.join(lines) + '\n'
