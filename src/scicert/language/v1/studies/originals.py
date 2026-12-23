"""Resolve study-local originals before ordinary scientific admission."""
from dataclasses import dataclass, field

from scicert.core.codec import raw_digest
from ..ast import Span
from ..physical_source import _text
from .balance import require
from .portable import ASSET_LIMIT, COUNT_LIMIT, TOTAL_LIMIT


@dataclass
class Originals:
    source: bytes
    bindings: dict = field(default_factory=dict)
    bodies: dict = field(default_factory=dict)
    # Each entry maps a compiled string literal to the original expression.
    edits: list = field(default_factory=list)

    def location(self, span):
        """Translate offsets in the admitted prefix back to the authored UTF-8 file."""
        if not self.edits:
            return span

        def offset(pos, right):
            delta = 0
            for start, end, origin in self.edits:
                if pos < start:
                    break
                if pos < end:
                    return origin.end if right and pos > start else origin.start
                delta = origin.end - end
            return pos + delta

        start, end = offset(span.start, False), offset(span.end, True)
        prefix = self.source[:start].decode("utf-8", errors="replace")
        return Span(start, end, prefix.count("\n") + 1, len(prefix.rsplit("\n", 1)[-1]) + 1)


def authorized_asset_reader(inventory, *, access):
    """Resolve opaque public study slots. Never load a sealed outcome into the predictor."""
    from scicert.core.errors import require as admitted

    request = dict(access)

    def asset(slot, node):
        item = inventory.requirement(slot)
        admitted(item.use in {"predict", "develop"}, "CUSTODY_SPLIT")
        raw, receipt = inventory.open(slot, **request)
        request["expected_head"] = receipt["access_head"]
        return raw

    return asset


def resolve(module, study, asset):
    """Lower top-level study_source(function) and study_asset(path) declarations.

    Source capture is an exact prefix ending at the selected function, so
    helpers are included and later observations and requests cannot leak in.
    The normal compiler still checks the original function and the resulting
    scientific program. No candidate is executed by this pass.
    """
    raw = module.source[:study.span.start]
    result = Originals(raw)
    functions = {}
    shadowed = {d.get("name") for d in module.declarations}
    parts, cursor, length, total = [], 0, 0, 0
    for declaration in module.declarations:
        if declaration is study:
            break
        if declaration.kind == "function":
            functions[declaration["name"]] = declaration
        if declaration.kind != "let":
            continue
        call = declaration["value"]
        if call.kind != "call" or call["callee"].kind != "name":
            continue
        op = call["callee"]["name"]
        if op not in {"study_source", "study_asset"} or op in shadowed:
            continue
        key = declaration["name"]
        require(key != "null" and key not in result.bindings, "Use a distinct original name", declaration)
        args = call["arguments"]
        require(len(args) == 1 and args[0]["name"] is None, f"{op} expects one argument", call)
        item = args[0]["value"]
        if op == "study_source":
            require(item.kind == "name" and item["name"] in functions,
                    "Select a function declared above this binding", item)
            function = functions[item["name"]]
            end = function.span.end
            require(not result.edits or end < result.edits[0][2].start,
                    "Declare the predictor and its helpers before any study bindings", item)
            body = raw[:end]
            origin = {"kind": "source", "function": item["name"], "end": end, "line": function.span.line}
        else:
            path = _text(item)
            body = asset(path, item)
            origin = {"kind": "asset", "path": path, "line": item.span.line}
        total += len(body)
        require(len(result.bodies) < COUNT_LIMIT and len(body) <= ASSET_LIMIT and total <= TOTAL_LIMIT,
                "Too many or oversized study originals", call)
        digest = raw_digest(body)
        require(digest not in result.bodies, "Reuse the existing original binding", call)
        result.bodies[digest] = body
        result.bindings[key] = {**origin, "sha256": digest}
        start, stop = call.span.start, call.span.end
        unchanged = raw[cursor:start]
        replacement = ('"' + digest + '"').encode("ascii")
        length += len(unchanged)
        result.edits.append((length, length + len(replacement), call.span))
        parts.extend((unchanged, replacement))
        length += len(replacement)
        cursor = stop
    parts.append(raw[cursor:])
    lowered = b"".join(parts)
    from ..research_record import ACTIVE
    from ..ast import export
    book = ACTIVE.get()
    if book is not None:
        prefix = book.add("prefix", lowered, parents=("source",))
        book.document("original-bindings", {
            "authored_prefix": raw_digest(raw), "lowered_prefix": raw_digest(lowered),
            "references": result.bindings,
            "replacements": [{"compiled": [a, b], "authored": export(span)} for a, b, span in result.edits],
        }, parents=(prefix,))
    return result, lowered
