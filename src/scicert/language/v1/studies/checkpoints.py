"""Conditional predictions made before later measurements become available."""
from __future__ import annotations

from scicert.core.codec import raw_digest

from ..compiler import compile_source, digest
from . import contrast, encoded
from .balance import require
from .workflow import literal


def declarations(node, declared, reserved):
    rows = literal(node)
    require(type(rows) is list and 1 <= len(rows) <= 8,
            "Declare one to eight ordered checkpoints", node)
    used = set(reserved)
    for row in rows:
        require(type(row) is dict and row.keys() == {"guard", "binding"},
                "Name each checkpoint guard and binding", node)
        for name in row.values():
            require(type(name) is str and name in declared and name not in used
                    and declared[name].kind == "let", "Select distinct checkpoint lets", node)
            used.add(name)
    return rows


def lower(rows, module, declared, reviewer, spec, dependencies):
    """A prefix must type-check without the next original or later definitions."""
    sites = {d["name"]: d.span.start for d in module.declarations if d.kind == "input"}
    edges = spec["dependencies"]
    pending = set(spec["observations"])
    opened = set(spec["inputs"])
    cursor, prior = spec["cutoff"], None
    stages, schedule = [], []
    for row in rows:
        key, name = row["guard"], row["binding"]
        guard, binding = declared[key], declared[name]
        require(cursor < guard.span.start and guard.span.end <= binding.span.start
                and binding.span.end <= declared["comparable"].span.start,
                "Order each guard and binding before comparable", guard)
        new = {k for k in pending if sites[k] < guard.span.start}
        require(new and new < pending, "Open new evidence and reserve separate final evidence", guard)
        opened.update(new)
        pending -= new
        gate = compile_source(module.source[:guard.span.end], dependencies)
        body = module.source[:binding.span.end]
        program = compile_source(body, dependencies)
        for prefix in (gate, program):
            require(prefix["inputs"].keys() == opened and all(
                prefix["inputs"][k] == reviewer["inputs"][k] for k in opened),
                "Declare the new originals before their guard and keep their types stable", guard)
        require(gate["bindings"][key]["name"] == "Bool" and new <= set(edges[key])
                and not {"result", "baseline", spec["charter"]["edit"]} & set(edges[key]),
                "Guard the new originals independently of the forecast and its control", guard)
        reached = set(edges[name])
        require(new <= reached and {"result", "baseline"} & reached
                and (prior is None or prior in reached) and name in edges["effect"],
                "Carry the frozen prediction and each new measurement through to the effect", binding)
        schedule.append({**row, "opens": sorted(new), "through": binding.span.end,
                         "guard_compilation": gate["identity"], "compilation": program["identity"],
                         "source_sha256": raw_digest(body), "lock_sha256": digest(program["lock"])})
        stages.append((body, program))
        cursor, prior = binding.span.end, name
    require(pending & set(edges["effect"]) and pending <= set(edges["comparable"]),
            "Check the reserved originals and measure the effect on final evidence", declared["comparable"])
    spec["checkpoints"] = schedule
    spec["final_observations"] = sorted(pending)
    return stages


def binding_order(tables, selection=None):
    """Use table declaration order within the current reveal only."""
    return [key for key in tables if selection is None or key in selection]


def access_order(spec):
    """Expose exact file order separately from sorted cumulative role sets."""
    def files(tables, selected=None):
        return [tables[k]["file"] for k in binding_order(tables, selected)]

    groups = [{"phase": "issue-only", "files": files(spec["inputs"])}]
    phase = "issued"
    for row in spec["checkpoints"]:
        groups.append({"phase": phase, "files": files(spec["observations"], row["opens"])})
        phase = "after-" + row["binding"]
    groups.append({"phase": phase, "files": files(spec["observations"], spec["final_observations"])})
    return groups


def _match(base, issued, count, block):
    """Project the original issue without accepting extra fields or omitted pins."""
    if count == 0:
        require(encoded(base) == encoded(issued), "Restore the complete prediction before the first reveal", block)
        return
    require(issued.get("issuance") == "checkpoint" and type(issued.get("assets")) is dict,
            "Supply the saved checkpoint", block)
    # Account for every file before reopening a saved group. Projecting
    # just the issue pins would hide unexpected final observations or a
    # missing intermediate group until after its files had been read.
    spec = base["specification"]
    expected = set(base["assets"])
    for step, saved in zip(spec["checkpoints"][:count], issued["checkpoints"], strict=True):
        names = {spec["observations"][k]["file"] for k in step["opens"]}
        require(type(saved) is dict and saved.keys() == {
                    "binding", "guard", "issued_sha256", "assets", "admission_sha256", "execution_sha256", "value"}
                and saved["binding"] == step["binding"] and saved["guard"] == step["guard"]
                and type(saved["assets"]) is dict and saved["assets"].keys() == names
                and all(k in issued["assets"] and issued["assets"][k] == saved["assets"][k] for k in names),
                "Restore the ordered checkpoint records and original file identities", block)
        expected.update(names)
    require(issued["assets"].keys() == expected, "Restore the exact checkpoint file list", block)
    original = dict(issued)
    del original["checkpoints"]
    original.update(issuance="prediction_only",
                    assets={k: v for k, v in original["assets"].items() if k in base["assets"]})
    require(encoded(original) == encoded(base), "Restore the original prediction before reopening evidence", block)


def advance(module, block, base, issued, stages, bind, inputs, pins, dependencies):
    """Reconstruct saved prefixes, allowing at most one more reveal on this call."""
    from .evidence_program import ISSUE, _execute, _guard

    spec = base["specification"]
    opts = spec["options"]
    saved = issued.get("checkpoints", [])
    require(type(saved) is list and len(saved) <= len(stages), "Invalid checkpoint count", block)
    _match(base, issued, len(saved), block)
    current = base
    for index, (step, pair) in enumerate(zip(spec["checkpoints"], stages)):
        guard, binding = step["guard"], step["binding"]
        predecessor = raw_digest(encoded(current))
        if index < len(saved):
            require(saved[index]["issued_sha256"] == predecessor,
                    f"Restore the predecessor of checkpoint {binding} before reopening its originals", block)
        bind("observations", step["opens"])
        admission, refusal = _guard(module, guard, inputs, opts, dependencies)
        if refusal is not None:
            require(index == len(saved), "A previously admitted original now fails its guard", block)
            reason = f"Checkpoint {binding} withheld because {guard} failed"
            return {**current, **contrast.incomparable(reason), "issued_sha256": predecessor,
                    "refusal": refusal, "assessment": {guard: admission}, "assets": dict(sorted(pins.items())),
                    "proposal": None, "independent_improvement": False, "eligible_for_training": False,
                    "promotion_authorized": False}
        rows = _execute(pair, inputs, ISSUE + (guard, binding), opts, dependencies)
        require(rows[guard]["value"] == admission["value"] and all(
            rows[k]["value"] == base["forecast"][k]["value"] for k in ISSUE),
            "Checkpoint changed the guard, forecast or control", block)
        snapshot = {"binding": binding, "guard": guard, "issued_sha256": predecessor,
                    "assets": {spec["observations"][k]["file"]: pins[spec["observations"][k]["file"]]
                               for k in step["opens"]}, "admission_sha256": digest(admission),
                    "execution_sha256": digest(rows[binding]), "value": rows[binding]["value"]}
        current = {**base, "assets": dict(sorted(pins.items())), "issuance": "checkpoint",
                   "checkpoints": [*current.get("checkpoints", []), snapshot]}
        if index == len(saved):
            return current
        require(encoded(saved[index]) == encoded(snapshot) and all(
            issued["assets"].get(k) == pin for k, pin in snapshot["assets"].items()),
                f"Restore checkpoint {binding} and its originals before the next reveal", block)
        if index + 1 == len(saved):
            require(encoded(current) == encoded(issued),
                    "Restore the complete checkpoint before further observation access", block)
    return None
