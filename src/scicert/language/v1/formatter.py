"""Canonical readable formatting of the complete SciCert 1.0 source grammar.

Formatting parses syntax without type checking or execution. Comments are
carried by the gaps between source tokens, outside the semantic AST.
"""
from __future__ import annotations

import json
from bisect import bisect_left
from difflib import SequenceMatcher
import re

from .ast import LanguageError, Node
from .parser import DEFAULT_LIMITS, Parser, tokenize


# A successful result must fit the source limit on its next formatting pass.
MAX_FORMATTED_BYTES = DEFAULT_LIMITS.max_source_bytes
_LINE_COMMENT = re.compile(rb'(?:#|//)[^\r\n]*')
BINARY_PRECEDENCE = {'or': 1, 'and': 2, '==': 4, '!=': 4, '<': 4, '<=': 4,
                     '>': 4, '>=': 4, '+': 5, '-': 5, '*': 6, '/': 6, '^': 8}


def quoted(value):
    # The source lexer accepts DEL only as an escape inside a string.
    return json.dumps(value, ensure_ascii=False).replace('\x7f', r'\u007f')


def indent(level):
    return '    ' * level


def effects(node):
    values = node['effects']
    if values == ('pure',) and node.kind != 'foreign' and not node.get('format_explicit_effect'):
        return ''
    return ' with {' + ', '.join(values) + '}'


def annotation(node):
    if node.kind == 'type':
        result = node['name']
        if node['args']:
            def argument(value):
                if isinstance(value, Node):
                    return annotation(value)
                if isinstance(value, tuple):
                    return '[' + ', '.join(str(axis) for axis in value) + ']'
                if isinstance(value, str):
                    return quoted(value)
                return str(value)
            result += '<' + ', '.join(argument(a) for a in node['args']) + '>'
        return result
    if node.kind == 'function_type':
        params = ', '.join(annotation(t) for t in node['parameters'])
        return '(fn(' + params + ') -> ' + annotation(node['result']) + effects(node) + ')'
    raise LanguageError('UNSUPPORTED_FORMAT_NODE', f'cannot format type {node.kind}', node.span)


def generics(parameters):
    if not parameters:
        return ''
    return '<' + ', '.join(p['name'] + ': ' + annotation(p['type']) for p in parameters) + '>'


def parameters(values):
    return '(' + ', '.join(p['name'] + ': ' + annotation(p['type']) for p in values) + ')'


def pattern(node):
    if node.kind == 'wildcard':
        return '_'
    if node.kind == 'pattern':
        return node['name'] + ('(' + ', '.join(node['bindings']) + ')' if node['bindings'] else '')
    return expression(node)


def expression(node, minimum=0, level=0):
    kind = node.kind
    precedence = 10
    if kind == 'number':
        result = node['text']
    elif kind == 'string':
        result = quoted(node['value'])
    elif kind == 'bool':
        result = 'true' if node['value'] else 'false'
    elif kind == 'name':
        result = node['name']
    elif kind == 'quantity':
        result = node['text'] + ' [' + node['unit'] + ']'
    elif kind == 'array':
        result = '[' + ', '.join(expression(x, level=level) for x in node['items']) + ']'
    elif kind == 'record_value':
        result = '{' + ', '.join(p['name'] + ': ' + expression(p['value'], level=level) for p in node['members']) + '}'
    elif kind == 'unary':
        precedence = 3 if node['op'] == 'not' else 7
        separator = ' ' if node['op'] == 'not' else ''
        result = node['op'] + separator + expression(node['operand'], precedence, level)
    elif kind == 'binary':
        op = node['op']
        precedence = BINARY_PRECEDENCE[op]
        # Left-associative operators require parentheses around equal-precedence
        # right children; power has the opposite associativity and admits unary RHS.
        left_min = precedence + (1 if op == '^' or precedence == 4 else 0)
        right_min = 7 if op == '^' else precedence + 1
        result = expression(node['left'], left_min, level) + ' ' + op + ' ' + expression(node['right'], right_min, level)
    elif kind == 'conditional':
        precedence = 0
        result = ('if ' + expression(node['condition'], level=level) + ' then ' +
                  expression(node['then'], level=level) + ' else ' + expression(node['otherwise'], level=level))
    elif kind == 'match':
        precedence = 0
        result = 'match ' + expression(node['value'], level=level) + ' {\n'
        result += '\n'.join(indent(level + 1) + pattern(arm['pattern']) + ' => ' +
                            expression(arm['value'], level=level + 1) + ';' for arm in node['arms'])
        result += '\n' + indent(level) + '}'
    elif kind == 'lambda':
        result = 'fn' + parameters(node['parameters']) + ' -> ' + annotation(node['result']) + effects(node)
        if node['limit'] is not None:
            result += ' limit(' + expression(node['limit'], level=level) + ')'
        result += ' ' + block(node['body'], level)
    elif kind == 'call':
        precedence = 9
        args = []
        for arg in node['arguments']:
            prefix = arg['name'] + ' = ' if arg['name'] is not None else ''
            args.append(prefix + expression(arg['value'], level=level))
        result = expression(node['callee'], precedence, level) + '(' + ', '.join(args) + ')'
    elif kind == 'field':
        precedence = 9
        result = expression(node['value'], precedence, level) + '.' + node['name']
    elif kind == 'index':
        precedence = 9
        value = expression(node['value'], precedence, level)
        if node['value'].kind == 'number':
            value = '(' + value + ')'
        result = value + '[' + ', '.join(expression(i, level=level) for i in node['indices']) + ']'
    else:
        raise LanguageError('UNSUPPORTED_FORMAT_NODE', f'cannot format expression {kind}', node.span)
    return '(' + result + ')' if precedence < minimum else result


def block(body, level):
    if not body:
        return '{}'
    return '{\n' + '\n'.join(statement(node, level + 1) for node in body) + '\n' + indent(level) + '}'


def statement(node, level=0):
    prefix = indent(level)
    kind = node.kind
    if kind in {'let', 'var'}:
        result = kind + ' ' + node['name']
        if node['type'] is not None:
            result += ': ' + annotation(node['type'])
        result += ' = ' + expression(node['value'], level=level) + ';'
    elif kind == 'assign':
        result = node['name'] + ' := ' + expression(node['value'], level=level) + ';'
    elif kind in {'return', 'emit'}:
        result = kind + ' ' + expression(node['value'], level=level) + ';'
    elif kind == 'expression':
        result = expression(node['value'], level=level)
        # An expression statement starting `if (` belongs to statement grammar.
        if node['value'].kind == 'conditional':
            result = '(' + result + ')'
        result += ';'
    elif kind in {'break', 'continue'}:
        result = kind + ';'
    elif kind == 'if':
        result = 'if (' + expression(node['condition'], level=level) + ') ' + block(node['then'], level)
        braced_else = node.get('format_braced_else', False)
        if node['otherwise'] or braced_else:
            if not braced_else and len(node['otherwise']) == 1 and node['otherwise'][0].kind == 'if':
                result += ' else ' + statement(node['otherwise'][0], level).removeprefix(prefix)
            else:
                result += ' else ' + block(node['otherwise'], level)
    elif kind in {'for', 'parallel', 'scan'}:
        result = ('parallel ' if kind == 'parallel' else '') + 'for ' + node['name'] + ' in ' + expression(node['iterable'], level=level)
        if kind in {'parallel', 'scan'}:
            result += ' collect ' + node['collect']
        result += ' ' + block(node['body'], level)
    elif kind == 'while':
        result = ('while (' + expression(node['condition'], level=level) + ') limit ' +
                  expression(node['limit'], level=level) + ' ' + block(node['body'], level))
    else:
        raise LanguageError('UNSUPPORTED_FORMAT_NODE', f'cannot format statement {kind}', node.span)
    return prefix + result


def member(node, level=1):
    if node.kind == 'investigation_member':
        kind = ': ' + annotation(node['type']) if node['type'] else ''
        value = expression(node['value'], level=level)
        return indent(level) + node['binding']['name'] + kind + ' = ' + value + ';'
    if node.kind == 'question_member':
        role = node['role']
        result = role + ' ' + node['binding']['name']
        if role == 'unknown':
            result += ''.join(', ' + ref['name'] for ref in node.get('more', ()))
            result += ': ' + annotation(node['type'])
        else:
            if role == 'evidence':
                result += ' via ' + node['route']
            if 'target' in node.fields:
                result += (' using ' if role == 'revision' else ' for ') + node['target']['name']
            if node.get('given'):
                result += ' given ' + ', '.join(ref['name'] for ref in node['given'])
            if role == 'distinguish':
                result += ' between ' + ', '.join(ref['name'] for ref in node['pair'])
            else:
                result += ' = ' + expression(node['value'], level=level)
        result += ';'
    elif node.kind == 'property':
        result = node['name'] + ' = ' + expression(node['value'], level=level) + ';'
    elif node.kind == 'model_variable':
        result = node['role'] + ' ' + node['name'] + ': ' + annotation(node['type'])
        if node['value'] is not None:
            result += ' = ' + expression(node['value'], level=level)
        result += ';'
    elif node.kind == 'equation':
        result = ('equation ' + node['name'] + ' = ' + expression(node['left'], 5, level) +
                  ' == ' + expression(node['right'], 5, level) + ';')
    elif node.kind == 'constraint':
        result = 'constraint ' + node['name'] + ' = ' + expression(node['value'], level=level) + ';'
    else:
        raise LanguageError('UNSUPPORTED_FORMAT_NODE', f'cannot format scientific member {node.kind}', node.span)
    return indent(level) + result


def declaration(node):
    kind = node.kind
    if kind == 'import':
        result = 'import ' + node['name'] + ' version ' + quoted(node['version'])
        if node['alias'] is not None:
            result += ' as ' + node['alias']
        if 'only' in node.fields:
            result += ' only [' + ', '.join(node['only']) + ']'
        return result + ';'
    if kind == 'input':
        return 'input ' + node['name'] + ': ' + annotation(node['type']) + ';'
    if kind == 'type_alias':
        return 'type ' + node['name'] + generics(node['generics']) + ' = ' + annotation(node['type']) + ';'
    if kind in {'record', 'enum'}:
        opening = kind + ' ' + node['name'] + generics(node['generics']) + ' {'
        rows = []
        if kind == 'record':
            rows = [indent(1) + p['name'] + ': ' + annotation(p['type']) + ';' for p in node['members']]
        else:
            for case in node['cases']:
                payload = '(' + ', '.join(annotation(t) for t in case['types']) + ')' if case['types'] else ''
                rows.append(indent(1) + case['name'] + payload + ';')
        return opening + ('\n' + '\n'.join(rows) + '\n' if rows else '') + '}'
    if kind in {'function', 'foreign'}:
        result = ('foreign ' if kind == 'foreign' else '') + 'fn ' + node['name']
        if kind == 'function':
            result += generics(node['generics'])
        result += parameters(node['parameters']) + ' -> ' + annotation(node['result'])
        result += effects(node)
        if kind == 'foreign':
            return result + ' = ' + node['binding'] + ';'
        if node['limit'] is not None:
            result += ' limit(' + expression(node['limit']) + ')'
        return result + ' ' + block(node['body'], 0)
    if kind == 'let':
        return statement(node)
    if kind == 'scientific':
        result = node['category'] + ' ' + node['name']
        if node['category'] == 'investigation':
            result += ' for ' + node['target']['name']
        elif node['category'] == 'component':
            result += parameters(node['parameters']) + ' -> ' + annotation(node['result'])
        result += ' {'
        if node['members']:
            result += '\n' + '\n'.join(member(m) for m in node['members']) + '\n'
        return result + '}'
    raise LanguageError('UNSUPPORTED_FORMAT_NODE', f'cannot format declaration {kind}', node.span)


class _FormattingParser(Parser):
    """Keep syntax with attached notes in this private rendering tree only."""

    def __init__(self, source):
        super().__init__(source)
        self.omitted_tokens = set()

    def node(self, kind, start, **fields):
        if fields.get('effects') == ('pure',) and kind != 'foreign':
            end = fields['result'].span.end
            first = bisect_left(self.tokens, end, key=lambda t: t.span.start)
            if self.tokens[first].text == 'with':
                # An explicit default has exactly the tokens "with { pure }".
                if _LINE_COMMENT.search(self.raw[end:self.tokens[first + 4].span.start]):
                    fields['format_explicit_effect'] = True
                else:
                    self.omitted_tokens.update(range(first, first + 4))
        if kind == 'if' and self._commented_else(fields['otherwise']):
            fields['format_braced_else'] = True
        return super().node(kind, start, **fields)

    def _commented_else(self, branch):
        # An empty else and the braces around a single nested if normally
        # disappear. Keep the branch when its delimiters carry a comment.
        end = self.tokens[self.index - 1].span.end
        if not branch:
            tail = self.tokens[self.index - 3:self.index]
            if [t.text for t in tail] != ['else', '{', '}']:
                return False
            start = self.tokens[self.index - 4].span.end
            if _LINE_COMMENT.search(self.raw[start:end]):
                return True
            self.omitted_tokens.update(range(self.index - 3, self.index))
        if len(branch) == 1 and branch[0].kind == 'if' and branch[0].span.end < end:
            child = branch[0].span
            first = bisect_left(self.tokens, child.start, key=lambda t: t.span.start)
            start = self.tokens[first - 3].span.end  # the preceding then-block's closing brace
            if (_LINE_COMMENT.search(self.raw[start:child.start])
                    or _LINE_COMMENT.search(self.raw[child.end:end])):
                return True
            self.omitted_tokens.update((first - 1, self.index - 1))
        return False


def _comments(raw, tokens):
    """Yield the next token index, same-line attachment, and exact comment text."""
    end = 0
    for i, token in enumerate(tokens):
        gap = raw[end:token.span.start]
        first_newline = gap.find(b'\n')
        for match in _LINE_COMMENT.finditer(gap):
            trailing = i > 0 and (first_newline == -1 or match.start() < first_newline)
            yield i, trailing, match[0]
        end = token.span.end


def _token_pairs(parser, formatted):
    # Once the parser's elided clauses are accounted for, only grouping
    # parentheses can change. Align each short run between two fixed tokens.
    def anchors(tokens, omitted):
        parentheses = []
        for i, token in enumerate(tokens):
            if i in omitted:
                continue
            if token.text in {'(', ')'}:
                parentheses.append(i)
            else:
                yield parentheses, i, token
                parentheses = []

    original = parser.tokens
    for (before, old, a), (after, new, b) in zip(
            anchors(original, parser.omitted_tokens), anchors(formatted, ()), strict=True):
        if (a.kind, a.value) != (b.kind, b.value):
            raise LanguageError('FORMAT_TOKEN_MISMATCH', 'canonical token differs from source', a.span)
        left = [original[i].text for i in before]
        right = [formatted[j].text for j in after]
        if left == right:
            yield from zip(before, after)
        elif left and right:
            for i, j, size in SequenceMatcher(None, left, right, autojunk=False).get_matching_blocks():
                yield from zip(before[i:i + size], after[j:j + size])
        yield old, new


def _restore_comments(parser, canonical, comments):
    raw, tokens = tokenize(canonical)
    pairs = list(_token_pairs(parser, tokens))
    groups = {}
    last = 0
    for boundary, trailing, text in comments:
        i = bisect_left(pairs, boundary, key=lambda p: p[0])
        target = pairs[i - 1][1] + 1 if trailing and i else pairs[i][1]
        last = max(last, target)
        groups.setdefault(last, []).append((trailing, text))

    pieces = []
    end = 0
    line_indent = b''
    for i, token in enumerate(tokens):
        gap = raw[end:token.span.start]
        if b'\n' in gap:
            line_indent = gap.rsplit(b'\n', 1)[1]
        if i in groups:
            notes = iter(groups[i])
            trailing, first = next(notes)
            # Keep a canonical blank line between declarations. Interior notes
            # at the end of a block sit one indent deeper than its closing brace.
            separator = b'\n' * max(1, gap.count(b'\n'))
            resume_indent = line_indent
            if i and b'\n' not in gap and token.text not in {'}', 'else'}:
                resume_indent += b'    '
            note_indent = resume_indent + (b'    ' if token.text == '}' else b'')
            if trailing:
                pieces.extend((b' ', first, separator))
            else:
                pieces.extend((separator if i else b'', note_indent, first, b'\n'))
            for _, text in notes:
                pieces.extend((note_indent, text, b'\n'))
            gap = resume_indent
        pieces.extend((gap, raw[token.span.start:token.span.end]))
        end = token.span.end
    if sum(map(len, pieces)) > MAX_FORMATTED_BYTES:
        raise LanguageError('FORMAT_RESOURCE_LIMIT', 'formatted source exceeds the output limit')
    return b''.join(pieces).decode('utf-8')


def format_source(source: bytes | str) -> str:
    """Return canonical source; never modify inputs or authorize their claims."""
    parser = _FormattingParser(source)
    try:
        module = parser.parse()
    except RecursionError as error:
        raise LanguageError('DEPTH_RESOURCE_LIMIT', 'host parser depth limit exceeded') from error
    header = 'language ' + quoted(module.language) + ';\nmodule ' + module.name + ' version ' + quoted(module.version) + ';'
    result = header + ''.join('\n\n' + declaration(node) for node in module.declarations) + '\n'
    if len(result.encode('utf-8')) > MAX_FORMATTED_BYTES:
        raise LanguageError('FORMAT_RESOURCE_LIMIT', 'formatted source exceeds the output limit')
    if _LINE_COMMENT.search(module.source):
        comments = list(_comments(module.source, parser.tokens))
        if comments:
            return _restore_comments(parser, result, comments)
    return result
