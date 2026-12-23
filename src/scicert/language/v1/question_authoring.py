"""Source-level abbreviations and author views for symbolic questions."""
from __future__ import annotations

from .ast import LanguageError, Node
from .formatter import annotation
from .parser import DEFAULT_LIMITS, tokenize


def expand_members(block):
    """Resolve local shorthand before linkage, preserving each original name span."""
    members = block["members"]
    decisions = [m["binding"] for m in members if m["role"] == "decision"]
    result = []
    for item in members:
        if item.get("more"):
            for binding in (item["binding"], *item["more"]):
                result.append(Node(item.kind, {"role": "unknown", "binding": binding,
                                               "type": item["type"]}, item.span))
        elif item["role"] in {"evidence", "distinguish"} and "target" not in item.fields:
            if len(decisions) != 1 or decisions[0].span.start >= item.span.start:
                raise LanguageError(
                    "QUESTION_TARGET", "declare a single earlier decision or write an explicit for target",
                    item["binding"].span,
                )
            result.append(Node(item.kind, {**item.fields, "target": decisions[0],
                                           "implicit_target": True}, item.span))
        else:
            result.append(item)
    return tuple(result)


def source_blocks(root):
    return [node for node in root.declarations if node.get("category") == "question"]


def explicit_source(root):
    """Materialize only omitted text. Keep author comments and original import spellings."""
    _, tokens = tokenize(root.source)
    index = {t.span.start: i for i, t in enumerate(tokens)}
    edits = []
    for block in source_blocks(root):
        members = expand_members(block)
        for item in block["members"]:
            if item.get("more"):
                extra = (": " + annotation(item["type"]) + ";\n    unknown ").encode()
                for ref in item["more"]:
                    comma = tokens[index[ref.span.start] - 1].span
                    edits.append((comma.start, comma.end, extra))
        for item in members:
            if item.get("implicit_target"):
                # The last token before 'for' is the route or distinction name.
                last = index[item["binding"].span.start] + (2 if item["role"] == "evidence" else 0)
                at = tokens[last].span.end
                edits.append((at, at, (" for " + item["target"]["name"]).encode()))
        if not any(m["role"] == "budget" and m["binding"]["name"] == "observations" for m in members):
            # Inserting a declaration must never capture an existing name.
            for node in (*root.declarations, *(m["binding"] for m in members)):
                name = node["name"]
                if node.kind == "import":
                    name = node["alias"] or name.split(".")[0]
                if name == "observations":
                    raise LanguageError("QUESTION_EXPANSION_NAME",
                                        "rename observations to write the default budget explicitly", node.span)
            at = block.span.end - 1
            edits.append((at, at, b"\n    budget observations = 0;\n"))
    size = len(root.source) + sum(len(value) - (end - start) for start, end, value in edits)
    if size > DEFAULT_LIMITS.max_source_bytes:
        raise LanguageError("SOURCE_RESOURCE_LIMIT", "explicit questions exceed the source limit")
    parts, prior = [], 0
    for start, end, value in sorted(edits):
        parts.extend((root.source[prior:start], value))
        prior = end
    return b"".join((*parts, root.source[prior:]))


def _original(root, span):
    return root.source[span["start"]:span["end"]].decode()


def question_view(root, records, *, details=False, locked=False):
    """Describe what needs deciding in author vocabulary, without linked identifiers."""
    lines = [f"{root.name}@{root.version}  TYPED_QUESTIONS  (language {root.language})"]
    if locked:
        lines.append("Original module lock selected.")
    for node in root.declarations:
        line = node.span.line
        if node.kind == "input":
            lines.append(f"  Required input  {node['name']}  {annotation(node['type'])}  (line {line})")
        elif node.kind == "import":
            alias = " as " + node["alias"] if node["alias"] else ""
            lines.append(f"  Uses {node['name']}@{node['version']}{alias}  (line {line})")
        elif details and node.kind != "scientific":
            lines.append(f"  Source line {line}  " + root.source[node.span.start:node.span.end].decode())
    for record in records:
        lines.append(f"Open question {record['name']}  (line {record['span']['line']})")
        rows = record["members"]
        unknowns = [m for m in rows if m["role"] == "unknown"]
        if unknowns:
            lines.append("  To infer  " + ", ".join(m["name"] for m in unknowns))
        if record["budget_origins"]["observations"] == "default":
            lines.append("  Default  zero new observations. Override with budget observations = N.")
        for row in rows:
            role, name = row["role"], row["name"]
            if not details and role not in {"decision", "assume", "constraint", "minimize", "maximize", "budget"}:
                continue
            mapping = row["source_map"]
            line = mapping["name"]["line"]
            if role == "unknown":
                text = name + "  " + _original(root, mapping["type"])
            elif role == "budget":
                text = f"{name} = {row['limit']} (explicit)"
            else:
                text = name
                if "route" in row:
                    text += " via " + row["route"]
                if "target" in row:
                    text += (" using " if role == "revision" else " for ") + row["target"]
                    if row.get("target_origin") == "unique_decision":
                        text += " (inferred from the only decision)"
                if row.get("given"):
                    text += " given " + ", ".join(row["given"])
                if "pair" in row:
                    text += " between " + ", ".join(row["pair"])
                if "value" in mapping:
                    text += " = " + _original(root, mapping["value"])
            lines.append(f"  {role} {text}  (line {line})")
        for child in record["subquestions"]:
            message = {
                "NO_OBSERVATION_BUDGET": "no new observations allowed",
                "NO_DECLARED_DISTINCTION": "identical predictions",
                "OPEN": "open",
            }.get(child["status"], child["status"])
            link = ", link unproved" if child.get("parent_link") == "UNPROVED" else ""
            lines.append(f"  {child['parent']} needs {child['name']} ({message}{link})")
        if record["alternatives"]:
            lines.append("  Alternatives remain open  " + ", ".join(record["alternatives"]))
        if not record["subquestions"]:
            lines.append("  Add evidence for a claim or distinguish two alternatives.")
    lines.append("Static review only. Inputs, evidence, answers and improvement remain unverified.")
    if not details:
        lines.append("Use explain --source FILE for the obligations or add --expanded for explicit source.")
    return "\n".join(lines)
