"""Read ordinary Lean import headers from verifier-owned source files."""

import re

from .errors import VerificationError, require


MODULE_NAME = re.compile(r'[A-Z][A-Za-z0-9_]*(?:\.[A-Za-z_][A-Za-z0-9_]*)*')
MAX_SOURCE_BYTES = 16_000_000


def _clean_lean(source: bytes) -> str:
    """Erase comments and string bodies while preserving header line boundaries.

    The cohort uses ordinary ASCII dotted import names. Unsupported import
    header notation fails closed; no source-level macro is executed to discover
    dependencies. Nested Lean block comments are handled explicitly.
    """
    require(len(source) <= MAX_SOURCE_BYTES, 'BYTE_LIMIT', 'Owned source is too large')
    try:
        text = source.decode('utf-8')
    except UnicodeError as error:
        raise VerificationError('BUILD_IMPORT_SYNTAX', 'Owned source is not UTF-8') from error
    require(not text.startswith('\ufeff'), 'BUILD_IMPORT_SYNTAX', 'Owned import headers must not start with a BOM')
    result, index, nesting = [], 0, 0
    in_string = False
    while index < len(text):
        pair, char = text[index:index + 2], text[index]
        if nesting:
            if pair == '/-': nesting += 1; result.extend('  '); index += 2
            elif pair == '-/': nesting -= 1; result.extend('  '); index += 2
            else: result.append('\n' if char == '\n' else ' '); index += 1
        elif in_string:
            if char == '\\':
                result.extend('  '); index += 2
            else:
                if char == '"': in_string = False
                result.append('\n' if char == '\n' else ' '); index += 1
        elif pair == '/-': nesting = 1; result.extend('  '); index += 2
        elif pair == '--':
            end = text.find('\n', index)
            end = len(text) if end < 0 else end
            result.extend(' ' * (end - index)); index = end
        elif char == "'" and (literal := re.match(r"'(?:\\.|[^'\\\r\n])'", text[index:])):
            result.extend(' ' * len(literal.group())); index += len(literal.group())
        elif char == '"': in_string = True; result.append(' '); index += 1
        else: result.append(char); index += 1
    require(not nesting and not in_string, 'BUILD_IMPORT_SYNTAX', 'Unclosed comment or string in owned source')
    return ''.join(result)


def source_imports(source: bytes) -> tuple[str, ...]:
    cleaned = _clean_lean(source)
    result, header, continuing = [], True, False
    for line in cleaned.splitlines():
        line = line.strip()
        if not line:
            continue
        if line == 'prelude' and header and not result:
            continue
        if re.match(r'(?:(?:public|private|meta)\s+)?import\b', line):
            require(header, 'BUILD_IMPORT_SYNTAX', 'An import occurs after the module header')
            require(re.match(r'^import(?:\s|$)', line) is not None, 'BUILD_IMPORT_SYNTAX',
                    'This cohort requires ordinary import declarations')
            names = line[len('import'):].split()
            require(all(MODULE_NAME.fullmatch(name) for name in names),
                    'BUILD_IMPORT_SYNTAX', 'Unsupported import name or header notation')
            result.extend(names); continuing = True
            continue
        names = line.split()
        if header and continuing and names and all(MODULE_NAME.fullmatch(name) for name in names):
            result.extend(names)
            continue
        header, continuing = False, False
    return tuple(dict.fromkeys(result))
