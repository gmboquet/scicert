"""Bounded support diagnostics kept outside the verified execution trace."""
from dataclasses import dataclass, replace

from .ast import Span, export


@dataclass(frozen=True)
class DecisionPoint:
    source: str
    span: Span
    value: bool
    calls: tuple
    loops: tuple


class GuardTrace:
    """Observe only Boolean decisions already made by the runtime.

    Keep one decisive leaf, the active iteration stack and the branch which
    controls a literal return. No environment, input values or execution
    callbacks are retained. A diagnostic is never a new execution event.
    """

    def __init__(self):
        self.last = None
        self.condition = None
        self.loops = []

    def boolean(self, node, result, previous, origin, calls):
        # Logical composition returns the last evaluated operand. For a
        # user function preserve its return site, including early returns.
        if self.last is not previous:
            if node.kind == "binary" and node["op"] in ("and", "or"):
                return
            if node.kind in ("unary", "conditional", "match"):
                return
            if node.kind == "call" and len(self.last.calls) > len(calls):
                return
        self.last = DecisionPoint(origin, node.span, result, tuple(calls), tuple(self.loops))

    def enter_while(self, depth):
        # The predicate has already run. Its successful evaluation selects
        # this iteration even if the body does no further Boolean work.
        previous = self.condition
        parents = tuple(self.loops[:-1])
        point = self.last
        self.condition = (depth, replace(point, loops=parents + (self.loops[-1],)
                                         + point.loops[len(parents):]))
        return previous

    def literal_return(self, depth):
        if self.condition is not None and self.condition[0] == depth:
            point = self.condition[1]
            # An enclosing if outside a for/scan cannot identify which
            # iteration returned. In that case keep the literal's own site.
            if point.loops[:len(self.loops)] == tuple(self.loops):
                self.last = point

    def refusal(self, binding, root, prefix, dependencies, symbols):
        """Expose the original file offset, including a linked predicate."""
        from scicert.core.codec import raw_digest

        point = self.last
        sources = {raw_digest(body): body for body in dependencies}
        sources[raw_digest(prefix)] = root
        body = sources.get(point.source)
        where = point.span
        # Use the author's file digest in addition to the compiled guard
        # prefix. Skip the excerpt if a source cannot be resolved.
        excerpt = "" if body is None else body[where.start:min(where.end, where.start+256)].decode(
            "utf-8", errors="ignore")
        names = {s["linked_name"]: s["original_name"] for s in symbols}
        return {
            "guard": binding, "actual": False, "expected": True,
            "predicate": " ".join(excerpt.split()), "predicate_value": point.value,
            "span": export(where), "compiled_source_sha256": point.source,
            "source_sha256": raw_digest(body) if body is not None else point.source,
            "calls": [names.get(key, key) for key in point.calls],
            "iterations": [
                {"binding": name, "index": i, "span": export(span),
                 "source_sha256": raw_digest(root) if origin == raw_digest(prefix) else origin}
                for name, i, span, origin in point.loops
            ],
        }


def describe_refusal(detail):
    """One line for both the command and the structured language error."""
    path = [detail["guard"], *detail["calls"]]
    iterations = "".join(f" [{row['binding']} iteration {row['index']}]" for row in detail["iterations"])
    span = detail["span"]
    predicate = detail["predicate"] or "Boolean expression"
    value = str(detail["predicate_value"]).lower()
    return (f"{' → '.join(path)} returned false, expected true. "
            f"At L{span['line']}:{span['column']}{iterations}, {predicate} evaluated to {value}.")
