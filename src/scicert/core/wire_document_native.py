"""Build a Lean grammar derivation retaining each original JSON token and separator."""
import json
import re

from .codec import canonical, decode
from .errors import require
from .lean_source import byte_source

MODULE = "SciCert.Wire.DocumentAssembly"
METHOD = MODULE + ".byte_document"
COMPOSITIONAL_BYTE_METHOD = MODULE + ".Doc.bytes_sound"
EXACT_BYTE_METHOD = MODULE + ".Doc.exact_bytes_sound"
_STRING = re.compile(r'"(?:[^"\\]|\\.)*"')
_INTEGER = re.compile(r'-?[0-9]+')
_SPACE = re.compile(r'[ \n\r\t]*')
_PLAIN_PIECE_SIZE = 512


def render_shape(value):
    """Emit the structural resource witness for an independently checked wire value."""
    grammar = "SciCert.Wire.Grammar."
    if type(value) is dict:
        fields = f"{grammar}FieldShapes.nil"
        for key, item in reversed(list(value.items())):
            fields = (f"{grammar}FieldShapes.cons {json.dumps(key)} _ _ _ _ _ _ _ _ "
                      f"({render_shape(item)}) ({fields})")
        return f"{grammar}Shape.object _ _ _ _ ({fields})"
    if type(value) is list:
        items = f"{grammar}Shapes.nil"
        for item in reversed(value):
            items = f"{grammar}Shapes.cons _ _ _ _ _ _ _ _ ({render_shape(item)}) ({items})"
        return f"{grammar}Shape.array _ _ _ _ ({items})"
    if type(value) is str:
        return f"{grammar}Shape.string {json.dumps(value)}"
    if type(value) is int:
        return f"{grammar}Shape.integer ({value})"
    if type(value) is bool:
        return f"{grammar}Shape.bool {str(value).lower()}"
    require(value is None, "WIRE_GRAMMAR_TOKEN")
    return f"{grammar}Shape.null"


def render_document(name, raw, *, source_limit=None, character_capture=False, compositional=False,
                    exact_byte_proof=False, prove_byte_length=False):
    """Return declarations and theorem names for a byte or ASCII character document.

    Character capture retains the original ASCII text in its lexical fragments.
    It avoids checking a single materialized copy of the entire byte list.
    Compositional capture checks unescaped fragments without rescanning them
    for escapes. In byte mode it derives the bytes from the checked grammar.
    It can also prove their length by summing the checked fragment lengths.
    The exact byte proof instead compares the derived bytes to a separate
    original-byte literal. It uses the grammar's own ASCII guarantee.
    """
    require(not exact_byte_proof or not (character_capture or compositional), "WIRE_GRAMMAR_CAPTURE")
    require(not prove_byte_length or (compositional and not character_capture), "WIRE_GRAMMAR_CAPTURE")
    lines, audits, _ = _render(
        name, raw, {}, source_limit, character_capture, compositional, exact_byte_proof, prove_byte_length,
    )
    return lines, audits


def render_character_edits(name, raw, edits, *, source_limit=None):
    """Capture an original and independent single-member edits in one Lean grammar scope.

    Each edit supplies an object key path and the new value. Keep the original
    spelling and whitespace outside that value and share unchanged derivations.
    """
    return _render(name, raw, edits, source_limit, True)


def _render(name, raw, edits, source_limit, character_capture, compositional=False, exact_byte_proof=False,
            prove_byte_length=False):
    bindings = [name, *edits]
    require(len(set(bindings)) == len(bindings) and all(
        type(binding) is str and re.fullmatch(r"[A-Za-z][A-Za-z0-9]*", binding)
        for binding in bindings
    ), "WIRE_GRAMMAR_BINDING")
    limit = 100_000 if source_limit is None else source_limit
    require(all(type(path) is tuple and path and all(type(key) is str for key in path)
                for path, _ in edits.values()), "WIRE_GRAMMAR_EDIT_PATH")
    edit_paths = {path for path, _ in edits.values()}
    parents = {path[:index] for path in edit_paths for index in range(len(path))}
    spans = {}
    text = ""
    lines = ["section", "set_option maxRecDepth 40000", "set_option maxHeartbeats 6000000",
             f"namespace {name}Syntax", f"open {MODULE}"]
    definitions = {}
    size = 0
    offset = 0

    def define(expression):
        nonlocal size
        if expression not in definitions:
            ref = "p" + str(len(definitions))
            declaration = f"def {ref} := {expression}"
            size += len(declaration) + 1
            require(size <= limit, "KERNEL_SOURCE_BYTE_LIMIT")
            lines.append(declaration)
            definitions[expression] = ref
        return definitions[expression]

    def space():
        nonlocal offset
        match = _SPACE.match(text, offset)
        offset = match.end()
        return define(f"space {json.dumps(match.group())} (by decide +kernel)")

    def token():
        nonlocal offset
        match = _STRING.match(text, offset)
        require(match is not None, "WIRE_GRAMMAR_TOKEN")
        offset = match.end()
        spelling = match.group()
        body = spelling[1:-1]
        if compositional and "\\" not in body:
            pieces = [define(f"plainPiece {json.dumps(body[start:start + _PLAIN_PIECE_SIZE])} (by rfl)")
                      for start in range(0, max(1, len(body)), _PLAIN_PIECE_SIZE)]
            return define("finishToken " + join_pieces(pieces))
        if len(body) <= 64:
            return define(f"token {json.dumps(body)} {json.dumps(json.loads(spelling))} (by rfl)")
        pieces = []
        chunk = ""
        for atom in re.finditer(r'\\u[0-9a-fA-F]{4}|\\.|[^\\]', body):
            chunk += atom.group()
            if len(chunk) >= 64 or atom.end() == len(body):
                value = json.loads('"' + chunk + '"')
                pieces.append(define(f"piece {json.dumps(chunk)} {json.dumps(value)} (by rfl)"))
                chunk = ""
        return define("finishToken " + join_pieces(pieces))

    def join_pieces(pieces):
        while len(pieces) > 1:
            pieces = [define(f"joinPieces {pieces[i]} {pieces[i+1]}") if i+1 < len(pieces) else pieces[i]
                      for i in range(0, len(pieces), 2)]
        return pieces[0]

    def consume(c):
        nonlocal offset
        require(text.startswith(c, offset), "WIRE_GRAMMAR_TOKEN")
        offset += len(c)

    def document(left=None, path=None):
        left = space() if left is None else left
        start = offset
        c = text[offset]
        if c in "{[":
            is_object = c == "{"
            end = "}" if is_object else "]"
            consume(c)
            entries = []
            lead = space()
            while text[offset] != end:
                if is_object:
                    key_start = offset
                    key = token()
                    child = (*path, json.loads(text[key_start:offset])) if path in parents else None
                    middle = space()
                    consume(":")
                    value = document(path=child)
                    entries.append(define(f"member {lead} {key} {middle} {value}"))
                else:
                    entries.append(document(lead))
                if text[offset] == end:
                    break
                consume(",")
                lead = space()
            consume(end)
            if entries:
                acc = define(("lastEntry " if is_object else "one ") + entries.pop())
                for entry in reversed(entries):
                    acc = define(f"prependEntry {entry} {acc} (by decide +kernel)" if is_object
                                 else f"prepend {entry} {acc}")
                node = define(("object " if is_object else "array ") + acc)
            else:
                node = define(("emptyObject " if is_object else "emptyArray ") + lead)
        elif c == '"':
            node = define("quoted " + token())
        elif c in "tfn":
            spelling = {"t": "true", "f": "false", "n": "null"}[c]
            consume(spelling)
            node = spelling + "Node"
        else:
            match = _INTEGER.match(text, offset)
            require(match is not None, "WIRE_GRAMMAR_TOKEN")
            spelling = match.group()
            consume(spelling)
            node = define(f"intNode {json.dumps(spelling)} ({spelling}) (by rfl)")
        if path in edit_paths:
            spans[path] = (start, offset)
        return define(f"framed {left} {node} {space()}")

    def parse(data, path=None):
        nonlocal text, offset
        require(type(data) is bytes and len(data) <= limit, "KERNEL_SOURCE_BYTE_LIMIT")
        decode(data)
        text = data.decode("ascii")
        offset = 0
        root = document(path=path)
        require(offset == len(text), "WIRE_GRAMMAR_TRAILING")
        return root

    roots = {name: parse(raw, () if edits else None)}
    require(edit_paths == spans.keys(), "WIRE_GRAMMAR_EDIT_PATH")
    edited = {}
    for binding, (path, replacement) in edits.items():
        start, end = spans[path]
        change = canonical(replacement)
        require(raw[start:end] != change, "WIRE_GRAMMAR_EDIT_UNCHANGED")
        edited[binding] = raw[:start] + change + raw[end:]
        roots[binding] = parse(edited[binding])

    ns = name + "Syntax"
    lines.append(f"end {ns}")
    audits = []
    for binding, root in roots.items():
        value_definition = f"def {binding}Value : SciCert.Wire.Value := {ns}.{root}.value"
        if character_capture:
            lines.extend([f"def {binding}Chars : List Char := {ns}.{root}.chars",
                          value_definition,
                          f"theorem {binding}Valid : SciCert.Wire.Grammar.Document {binding}Chars {binding}Value := "
                          f"{ns}.{root}.sound"])
        elif compositional:
            lines.extend([f"def {binding}Bytes : List UInt8 := {ns}.{root}.bytes",
                          value_definition,
                          f"theorem {binding}Valid : SciCert.Wire.Grammar.ByteDocument {binding}Bytes {binding}Value := "
                          f"{ns}.{root}.bytes_sound"])
            if prove_byte_length:
                lines.extend([f"def {binding}ByteCount : Nat := {ns}.{root}.charCount",
                              f"theorem {binding}ByteLength : {binding}Bytes.length = {binding}ByteCount := "
                              f"{ns}.{root}.bytes_length"])
        else:
            if exact_byte_proof:
                proof = f"{MODULE}.Doc.exact_bytes_sound {ns}.{root} {binding}Bytes (by decide +kernel)"
            else:
                proof = f"{MODULE}.byte_document {ns}.{root} {binding}Bytes (by decide +kernel) (by decide +kernel)"
            lines.extend([f"def {binding}Bytes : List UInt8 := {byte_source(raw)}",
                          value_definition,
                          f"theorem {binding}Valid : SciCert.Wire.Grammar.ByteDocument {binding}Bytes {binding}Value := "
                          + proof])
        lines.append(f"#print axioms {binding}Valid")
        audits.append(binding + "Valid")
    lines.append("end")
    if source_limit is not None:
        require(sum(len(line.encode("utf-8")) + 1 for line in lines) <= limit, "KERNEL_SOURCE_BYTE_LIMIT")
    return lines, audits, edited
