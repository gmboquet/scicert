"""Assembly helpers for source generated exclusively by owned templates."""

from .errors import require


class SourceLines:
    """Accumulate lines within a UTF-8 byte limit, including their terminating newlines."""

    def __init__(self, limit=None):
        self.lines = []
        self.remaining = limit

    def append(self, line):
        if self.remaining is not None:
            self.remaining -= len(line.encode("utf-8")) + 1
            require(self.remaining >= 0, "KERNEL_SOURCE_BYTE_LIMIT")
        self.lines.append(line)

    def extend(self, lines):
        for line in lines:
            self.append(line)

    def source(self):
        return "\n".join(self.lines) + "\n"


def ascii_byte_source(raw):
    """An owned ASCII string literal with exactly these UTF-8 bytes.

    Quote/backslash and JSON whitespace are escaped individually. Other bytes
    require the caller's existing numeric-list fallback. Nothing in ``raw`` can
    become Lean syntax outside the literal. Primitive input capture remains a
    stated host trust dependency; JSON interpretation remains in the kernel.
    """
    if type(raw) is not bytes or any(b not in (9,10,13) and not 32<=b<=126 for b in raw):
        return None
    escapes={9:r'\t',10:r'\n',13:r'\r',34:r'\"',92:r'\\'}
    literal=''.join(escapes.get(b,chr(b)) for b in raw)
    return '("'+literal+'".toUTF8.data.toList)'


def byte_source(raw):
    """Bounded-depth primitive capture, retaining every original byte."""
    compact=ascii_byte_source(raw)
    if compact is not None:
        return compact
    if type(raw) is not bytes:
        raise TypeError('Owned byte capture requires bytes')
    chunks=['['+','.join(map(str,raw[i:i+256]))+']' for i in range(0,len(raw),256)]
    def balanced(parts):
        if not parts:return '[]'
        if len(parts)==1:return parts[0]
        middle=len(parts)//2
        return '('+balanced(parts[:middle])+' ++ '+balanced(parts[middle:])+')'
    return balanced(chunks)


def kernel_decision(proposition, error_code):
    """Emit a closed owned obligation with a kernel-confirmed false diagnostic.

    Both arguments are verifier-owned source fragments, never producer text.
    Failed ``decide +kernel`` diagnostics otherwise recompute the full decision
    procedure using elaborator reduction. Only a separately kernel-proved
    negation permits the bounded rejection; a stuck negation stays an error.
    """
    return ("by\n  try decide +kernel\n  all_goals\n"
            f"    have denied : ¬ ({proposition}) := by decide +kernel\n"
            f'    fail "{error_code}: kernel verified the negation"')


def hoist_imports(source):
    imports=[];body=[]
    for line in source.splitlines():
        if line.startswith('import '):
            if line not in imports:imports.append(line)
        else:body.append(line)
    return '\n'.join(imports+body)+'\n'
