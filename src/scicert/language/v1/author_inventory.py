"""Private lexical inventory. Count study-specific work wherever it was written."""
from __future__ import annotations

import ast
from io import BytesIO
import json
import re
import sys
import tokenize

from .ast import LanguageError
from .compiler import digest, implementation_identity
from .modules import source_digest
from .parser import tokenize as sci_tokens

LANGUAGES = {"scicert", "python", "lean", "shell", "json", "notebook"}
PARTS = {"model", "search", "verification", "glue", "preprocessing", "import",
         "generated", "shared", "observation", "compiler", "plugin", "verifier"}
IGNORE = {"generated", "shared", "observation"}
PIN = re.compile(r"sha256:[0-9a-f]{64}")
TOTAL = 8_000_000


def require(ok, reason):
    if not ok:
        raise LanguageError("AUTHOR_INVENTORY", reason)


def tokenizer_identity():
    return digest({"format": "scicert-author-lexers/1", "python": list(sys.version_info[:3]),
                   "language": dict(implementation_identity())})


def _python(raw):
    lines, count, logical = set(), 0, 0
    for token in tokenize.tokenize(BytesIO(raw).readline):
        logical += int(token.type == tokenize.NEWLINE)
        if token.type in {tokenize.ENCODING, tokenize.ENDMARKER, tokenize.COMMENT,
                          tokenize.NEWLINE, tokenize.NL, tokenize.INDENT, tokenize.DEDENT}:
            continue
        require(token.type != tokenize.ERRORTOKEN, "unsupported Python token")
        count += 1
        lines.add(token.start[0])
    tree = ast.parse(raw)
    # Never evaluate code. Count executable literals as well as their carriers.
    children, unresolved = [], False
    for n in ast.walk(tree):
        if not isinstance(n, ast.Call):
            continue
        callee = n.func.id if isinstance(n.func, ast.Name) else getattr(n.func, "attr", "")
        language = None
        if callee in {"eval", "exec", "compile"}:
            language = "python"
        if callee in {"system", "popen"} or any(k.arg == "shell" for k in n.keywords):
            language = "shell"
        if callee in {"compile_source", "run_source", "run_workflow", "execute_program"}:
            language = "scicert"
        if language is not None:
            arg = n.args[0] if n.args else None
            if isinstance(arg, ast.Constant) and type(arg.value) in (str, bytes):
                children.append((language, arg.value))
            else:
                unresolved = True
    return count, lines, children, unresolved, logical


def _other(raw, language):
    """Frozen lexical rule for ordinary Lean, POSIX shell and data declarations.

    Numerals, identifiers, delimited literals, operators and punctuation are
    tokens. Ambiguous constructs leave the count open for independent review.
    """
    text = raw.decode("utf-8")
    lex = re.compile(r"""\s+|[\w][\w']*|"(?:\\.|[^"\\])*"|'[^'\n]*'|:=|=>|->|<=|>=|==|!=|&&|\|\||.""", re.S)
    pos, line, count, depth = 0, 1, 0, 0
    lines, children = set(), []
    open_count = False
    while pos < len(text):
        if language == "lean" and text.startswith("/-", pos):
            depth += 1
            pos += 2
            continue
        if depth:
            if text.startswith("-/", pos):
                depth -= 1
                pos += 2
            else:
                line += int(text[pos] == "\n")
                pos += 1
            continue
        if ((language == "lean" and text.startswith("--", pos)) or
                (language == "shell" and text[pos] == "#" and (not pos or text[pos-1].isspace()))):
            end = text.find("\n", pos)
            pos = len(text) if end == -1 else end
            continue
        match = lex.match(text, pos)
        word = match.group(0)
        if not word.isspace():
            lines.add(line)
            count += 1
            if word == '"' or (language == "shell" and (word in {"eval", "source", "`", "$"}
                                                        or text.startswith(("<<", "-c "), pos))):
                open_count = True
        line += word.count("\n")
        pos = match.end()
    return count, lines, children, open_count or depth != 0


def measure(raw, language, *, embedded=()):
    """Count one frozen tree. Embedded programs can also come from the host's decoder.

    Each additional element is (language, exact decoded payload). The host
    supplies only occurrences not already extracted by this lexer and retains
    their originating byte ranges in the private inventory.
    """
    remaining = TOTAL
    def visit(body, mode, depth, nested=()):
        nonlocal remaining
        if type(body) is str:
            body = body.encode("utf-8")
        require(type(body) is bytes and mode in LANGUAGES, "unregistered language or missing source")
        remaining -= len(body)
        require(depth <= 12 and remaining >= 0, "embedded source exceeds inventory limits")
        count, lines, children, incomplete, logical = 0, set(), [], False, 0
        try:
            if mode == "scicert":
                _, tokens = sci_tokens(body)
                for token in tokens:
                    if token.kind == "eof":
                        continue
                    count += 1
                    lines.add(token.span.line)
                    logical += int(token.text == ";")
                    if token.kind == "string" and token.value.lstrip().startswith('language "1.0"'):
                        children.append(("scicert", token.value))
            elif mode == "python":
                count, lines, children, incomplete, logical = _python(body)
            elif mode == "notebook":
                doc = json.loads(body)
                for cell in doc["cells"]:
                    if cell["cell_type"] == "code":
                        children.append(("python", "".join(cell["source"])))
            else:
                count, lines, children, incomplete = _other(body, mode)
                logical = len(lines)
        except (LanguageError, tokenize.TokenError, SyntaxError, ValueError, TypeError, KeyError,
                RecursionError, UnicodeError):
            incomplete = True
        sub = [visit(data, lang, depth + 1) for lang, data in (*children, *nested)]
        return {"digest": source_digest(body), "language": mode, "bytes": len(body), "own_tokens": count,
                "own_lines": len(lines), "logical_lines": logical + sum(c["logical_lines"] for c in sub), "nested": sub, "tokens": count + sum(c["tokens"] for c in sub),
                "lines": len(lines) + sum(c["lines"] for c in sub),
                "languages": sorted({mode} | {k for c in sub for k in c["languages"]}),
                "complete": not incomplete and all(c["complete"] for c in sub)}
    return visit(raw, language, 0, embedded)


def account(name, raw, language, role, *, excluded, embedded=()):
    """A changed generated file is charged in full. A renamed helper is not a library."""
    require(type(name) is str and name and type(raw) is bytes and role in PARTS, "unknown file or role")
    pin = source_digest(raw)
    omit = role in IGNORE and excluded.get(name) == (role, pin)
    row = {"name": name, "role": role, "digest": pin, "omitted": omit}
    if omit:
        return {**row, "tokens": 0, "lines": 0, "logical_lines": 0, "bytes": 0, "languages":[], "complete": True,
                "original_bytes":len(raw)}
    if role == "observation":
        return {**row, "tokens": 0, "lines": 0, "logical_lines": 0, "bytes": len(raw),
                "languages": [], "complete": False}
    return {**row, **measure(raw, language, embedded=embedded)}
