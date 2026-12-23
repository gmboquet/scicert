"""Whole-roster support, bounded paired execution and one authored reduction."""
from __future__ import annotations

from scicert.core.codec import raw_digest

from ..ast import LanguageError
from ..compiler import MAX_WIRE_BYTES, _guard_receipt, compile_source, decode_value, digest
from ..guard_trace import GuardTrace
from . import contrast, encoded
from .balance import require
from .portable import valid_path
from .table_inputs import decode_table
from .workflow import literal

MAX_BLOCKS = 512
ROSTER = {"row": "Registration", "many": True, "key": "id", "available": "available",
          "columns": {"id": "String", "available": "Integer", "group": "String", "weight": "Rational"}}


def _project(source, declarations, removed, substitute=None):
    """Leave the original positions of all retained equations intact."""
    raw = bytearray(source)
    for name in removed:
        span = declarations[name].span
        if span.start >= len(raw):
            continue
        replacement = bytearray(10 if c == 10 else 32 for c in source[span.start:span.end])
        if substitute and name == substitute[0]:
            text = substitute[1].encode("ascii")
            require(len(text) <= len(replacement) and 10 not in replacement[:len(text)],
                    "Keep the contribution binding on one line through its declared type", declarations[name])
            replacement[:len(text)] = text
        raw[span.start:span.end] = replacement
    return bytes(raw)


def _array(checked, name, block):
    typ = checked.binding_types[name]
    require(typ.name == "Array" and typ.args[1] is None and typ.args[0].name in checked.records,
            f"Return one identified record per member in {name}", block)
    record = typ.args[0]
    fields = dict(checked.record_fields(record))
    require("id" in fields and fields["id"].name == "String", f"Keep the member id in {name}", block)
    return record


def lower(node, spec, declared, checked, before, after, originals):
    """Build checked projections at boundaries named by the author."""
    params = literal(node)
    required = {"enable", "roster", "population", "group", "members", "groups", "width",
                "parts", "exclusive", "contribution"}
    require(type(params) is dict and params.keys() == required, "Declare the complete cohort policy", node)
    enable, name = params["enable"], params["contribution"]
    require(type(enable) is str and enable in declared and declared[enable].kind == "let"
            and declared[enable]["value"].kind == "bool"
            and declared[enable].span.end <= declared["admissible"].span.start,
            "Select the cohort with a Boolean source constant before admission", node)
    tables = spec["inputs"] | spec["observations"]
    population, parts, group = params["population"], params["parts"], params["group"]
    require(type(population) is str and population in spec["inputs"] and type(parts) is dict
            and parts.keys() <= tables.keys() and parts.get(population) == 1
            and parts.keys() & spec["observations"].keys()
            and all(type(count) is int and 1 <= count <= 1024 and tables[key].get("many")
                    and tables[key].get("key") and "columns" in tables[key] for key, count in parts.items()),
            "Declare positive row counts for each aligned array and one row per population member", node)
    member = tables[population]
    require(member["key"] == "id" and member["columns"]["id"] == "String" and type(group) is str
            and member["columns"].get(group) == "String", "Use string id and group fields in the population", node)
    require(valid_path(params["roster"]) and "/" not in params["roster"] and params["roster"].endswith(".csv")
            and params["roster"] not in {d["file"] for d in tables.values()},
            "Use a separate original CSV roster", node)
    require(all(type(params[k]) is int for k in ("members", "groups", "width"))
            and 1 <= params["groups"] <= params["members"] <= member["maximum"]
            and 1 <= params["width"] <= 65536 and params["members"] <= params["width"] * MAX_BLOCKS,
            "Declare bounded member, independent group and block counts", node)
    require(all(params["members"]*count <= tables[key]["maximum"] for key,count in parts.items()),
            "The declared tables cannot contain the whole registration", node)
    require(type(params["exclusive"]) is list and params["exclusive"],
            "Declare globally distinct lineage fields", node)
    seen = set()
    for keys in params["exclusive"]:
        require(type(keys) is list and keys, "Use nonempty lists of table.field names", node)
        for field in keys:
            require(type(field) is str and field.count(".") == 1 and field not in seen,
                    "Use each lineage field once", node)
            key, column = field.split(".")
            require(key in parts and tables[key]["columns"].get(column) == "String",
                    "Select a text lineage column of a partitioned table", node)
            seen.add(field)
    require(type(name) is str and name in declared and declared[name].kind == "let"
            and declared["comparable"].span.end <= declared[name].span.start
            and declared[name].span.end <= declared["effect"].span.start
            and name in spec["dependencies"]["effect"],
            "Define a per-member contribution between comparable and effect", node)
    for key in ("result", "baseline"):
        _array(checked, key, node)
    record = _array(checked, name, node)
    require(record.name.isascii() and not checked.structure_parameters[record.name]
            and any(d.kind == "record" and d["name"] == record.name for d in checked.module.declarations),
            "Use a concrete record for the reduction input", node)
    from .evidence_program import _induced
    # The ordinary graph already establishes the result and baseline dependencies
    # of effect. The contribution itself must join both to observed support.
    root = checked.module.name+"@"+checked.module.version
    links = _induced(after, root, originals, (name,))[name]
    require({"result", "baseline"} <= set(links) and spec["observations"].keys() & set(links)
            and all(population in spec["dependencies"][key] for key in ("result", "baseline")),
            "Use both matched forecasts and their observations in each contribution", node)
    def stage(raw):
        program = compile_source(raw, originals)
        return raw, program
    prediction = stage(_project(before, declared, ["admissible"]))
    common = stage(_project(after[:declared["comparable"].span.end], declared,
                            ["admissible", "result", "baseline"]))
    contribution = stage(_project(after[:declared[name].span.end], declared, ["admissible", "comparable"]))
    reduction = stage(_project(after, declared, ["admissible", "result", "baseline", "comparable", name],
                               (name, f"input {name}: Array<{record.name}>;")))
    require(reduction[1]["inputs"][name] == contribution[1]["bindings"][name],
            "Reduction record type differs from the per-member contribution", node)
    stages = dict(prediction=prediction, comparable=common, contribution=contribution, reduction=reduction)
    policy = {**params, "enabled": declared[enable]["value"]["value"], "cutoff": member["cutoff"],
              "stages": {k: {"compilation": p["identity"], "source_sha256": raw_digest(raw),
                             "lock_sha256": digest(p["lock"])} for k, (raw,p) in stages.items()}}
    if "module_locks" in spec:
        spec["module_locks"]["block"] = prediction[1]["lock"]
    return policy, stages


def partition(policy, inputs, roster, node):
    """Roster order is binding. Never deduplicate, seek a fit or split a group."""
    population = inputs[policy["population"]]
    require(len(population) == len(roster) == policy["members"], "Incomplete registered population", node)
    groups, blocks, current = set(), [], []
    weights = {}
    begin = 0
    for index, (row, registered) in enumerate(zip(population, roster)):
        r = registered.fields
        group = r["group"]
        require(row.fields["id"] == r["id"] and row.fields[policy["group"]] == group
                and group and 0 < r["weight"] <= 1 and r["weight"] == row.fields.get("weight", 1),
                f"Changed identity, group or unit weight at roster row {index+2}", node)
        weights[group] = weights.get(group, 0) + r["weight"]
        if not current or current[-1] != group:
            require(group not in groups, f"Split group at roster row {index+2}", node)
            if current and index-begin >= policy["width"]:
                blocks.append((begin,index,current))
                current, begin = [], index
            groups.add(group)
            current.append(group)
        require(index-begin < policy["width"], "A group crosses the registered block boundary", node)
    blocks.append((begin,len(roster),current))
    require(all(total == 1 for total in weights.values()), "Every registered group must have total weight one", node)
    require(len(groups) == policy["groups"] and len(blocks) <= MAX_BLOCKS,
            "Independent group count differs from the registration", node)
    return blocks


def layout(policy, inputs, node):
    for name, count in policy["parts"].items():
        if name in inputs:
            require(len(inputs[name]) == policy["members"]*count,
                    f"Missing or surplus aligned rows in {name}", node)
    for keys in policy["exclusive"]:
        seen = set()
        for key in keys:
            name, field = key.split(".")
            for index, row in enumerate(inputs.get(name, ())):
                value = row.fields[field]
                require(value and value not in seen, f"Missing or repeated identity at {key}[{index}]", node)
                seen.add(value)


def _slice(values, policy, start, end):
    parts = policy["parts"]
    return {key: value[start*parts[key]:end*parts[key]] if key in parts else value
            for key, value in values.items()}


def _entry(item):
    from ..execution_refusal import FORMAT
    row = {k: item[k] for k in ("identity", "compiled_identity", "steps", "limits", "outcome", "diagnostic")}
    if item.get("format") == FORMAT:
        row["terminal"] = item
    return row


def _rows(item, ids):
    value = item.get("value")
    if item["outcome"] != "SUCCESS" or value["kind"] != "array":
        return None
    rows = value["items"]
    if [v["fields"]["id"]["value"] for v in rows] != ids:
        return None
    return rows


def _runner(pair, bindings, limits, dependencies):
    """Validate a stage once. Isolate each execution including exhausted budgets."""
    from ..compiler import _block_runner
    run = _block_runner(*pair, limits, dependencies)

    def batch(xs):
        results = {}
        for key in bindings:
            try:
                results[key] = run(xs, key)
            except LanguageError as error:
                if "RESOURCE_LIMIT" not in error.code:
                    raise
                results[key] = dict(identity=None, compiled_identity=pair[1]["identity"], steps=None,
                                    limits=vars(limits), outcome="RESOURCE_LIMIT", value=None,
                                    diagnostic={"code": error.code, "message": error.message})
        return results
    return batch


def _forecast(item, ids):
    row = _entry(item)
    values = _rows(item, ids)
    if values is None:
        if item["outcome"] == "SUCCESS":
            # The language invocation succeeded but its member alignment did
            # not. Keep that distinction outside the execution diagnostic.
            value = item["value"]
            rows = value["items"] if value["kind"] == "array" else ()
            offset = next((i for i, (r, key) in enumerate(zip(rows, ids))
                           if r["fields"]["id"]["value"] != key), min(len(ids), len(rows)))
            row["alignment"] = {"first_mismatch": offset, "expected_count": len(ids),
                                "returned_count": len(rows), "value_sha256": digest(value)}
        return {**row, "matched": False}
    # Keep the issued scalar decisions and commitments to complete trajectories.
    # Reproduction must match the entire receipt, including inputs and steps.
    members = []
    for value in values:
        summary = {k: v for k, v in value["fields"].items()
                   if v["kind"] in ("string", "bool", "number", "quantity")
                   or (v["kind"] == "enum" and not v["values"])}
        members.append({"value_sha256": digest(value), "fields": summary})
    return {**row, "matched": True, "value_sha256": digest(item["value"]), "members": members}


def compute(module, study, asset, props, spec, stages, inputs, pins, bind, admission, *,
            dependencies, issue_only, issued, proof_backend, prediction_lock, adoption):
    from .evidence_program import PROFILE, _certificate, _issue_base, _limits

    node = props["cohort"]
    policy = spec["cohort"]
    raw = asset(policy["roster"], node)
    require(raw_digest(raw) not in pins.values(), "Keep registration separate from the member originals", node)
    roster = decode_table(raw, {**ROSTER, "file": policy["roster"], "cutoff": policy["cutoff"],
                               "maximum": policy["members"]}, node)
    pins[policy["roster"]] = raw_digest(raw)
    blocks = partition(policy, inputs, roster, node)
    layout(policy, inputs, node)
    options = spec["options"]
    limits = _limits(options)
    predict = _runner(stages["prediction"], ("result", "baseline"), limits, dependencies)
    ledger = []
    size = 0
    for start, end, groups in blocks:
        ids = [r.fields["id"] for r in roster[start:end]]
        subset = _slice(inputs, policy, start, end)
        forecasts = predict(subset)
        entry = {"first": start, "end": end, "groups": groups, "ids": ids,
                 **{key: _forecast(item, ids) for key,item in forecasts.items()}}
        entry["matched"] = all(entry[k]["matched"] for k in forecasts)
        if entry["matched"] and proof_backend is not None:
            entry["proof"] = _certificate(stages["prediction"], subset, proof_backend, study, options,
                                          dependencies, prediction_lock, forecast=forecasts["result"],
                                          originals=pins, adoption=adoption)
        size += len(encoded(entry))
        require(size < MAX_WIRE_BYTES, "Block summaries exceed the receipt budget", node)
        ledger.append(entry)
    matched = all(row["matched"] for row in ledger)
    base = {**_issue_base(module, spec), "command": "study", "profile": PROFILE, "specification": spec,
            "source_lines": {study["name"]: study.span.line}, "use": spec["charter"]["decision"],
            "assets": dict(sorted(pins.items())), "admission": _entry(admission), "blocks": ledger,
            "status": "INCONCLUSIVE", "issuance": "prediction_only" if matched else "incomplete_prediction",
            "authority": "exposed-development-only", "eligible_for_training": False,
            "independent_improvement": False, "promotion_authorized": False, "proposal": None,
            "proof": {"status": "OPEN", "scope": "whole-cohort alignment, reduction and independent support"}}
    require(len(encoded(base)) <= MAX_WIRE_BYTES, "Cohort issue exceeds the receipt budget", node)
    if issue_only:
        return base
    require(type(issued) is dict and encoded(issued) == encoded(base),
            "Match every registered forecast and control before opening measurements", node)
    if not matched:
        return base

    bind("observations")
    layout(policy, inputs, node)
    exposed = {**base, "issued_sha256": raw_digest(encoded(base)), "assets": dict(sorted(pins.items()))}
    source, program = stages["comparable"]
    trace = GuardTrace()
    gate = _guard_receipt(source, program, inputs, "comparable", limits, dependencies, trace)
    if gate["outcome"] != "SUCCESS" or not gate["value"]["value"]:
        report = {**exposed, "issuance": "incomplete_comparison", "comparison": _entry(gate)}
        if gate["outcome"] == "SUCCESS":
            report.update(contrast.incomparable("The cohort failed the independent observation support guard."))
            report.update(refusal=trace.refusal(
                "comparable", module.source, source, dependencies, program["lock"]["symbols"]))
        require(len(encoded(report)) <= MAX_WIRE_BYTES, "Incomplete review exceeds the receipt budget", node)
        return report

    label = policy["contribution"]
    score = _runner(stages["contribution"], ("result", "baseline", label), limits, dependencies)
    assessments, combined = [], []
    for block in ledger:
        xs = _slice(inputs, policy, block["first"], block["end"])
        runs = score(xs)
        values = _rows(runs[label], block["ids"])
        same = all(runs[k]["outcome"] == "SUCCESS" and digest(runs[k]["value"]) == block[k]["value_sha256"]
                   for k in ("result", "baseline"))
        ok = values is not None and same
        assessments.append({"first": block["first"], "end": block["end"], "matched": ok,
                            "receipts": {k: _entry(v) for k,v in runs.items()}})
        if ok:
            combined.extend(decode_value(v) for v in values)
    exposed.update(comparison=_entry(gate), scored_blocks=assessments, issuance="incomplete_comparison")
    if len(combined) != policy["members"]:
        require(len(encoded(exposed)) <= MAX_WIRE_BYTES, "Incomplete review exceeds the receipt budget", node)
        return exposed
    # The evaluator sees every compact contribution in the original order.
    # Only source equations decide exposure, power, loss and the next action.
    keys = ("effect", "satisfied", "revision") + contrast.extra(spec)
    reduce = _runner(stages["reduction"], keys, limits, dependencies)
    decision = reduce({**inputs, label: tuple(combined)})
    exposed["reduction"] = {k: _entry(v) for k,v in decision.items()}
    if any(v["outcome"] != "SUCCESS" for v in decision.values()):
        require(len(encoded(exposed)) <= MAX_WIRE_BYTES, "Incomplete review exceeds the receipt budget", node)
        return exposed
    report = {**exposed, "issuance": "exposed_assessment", "proposal": decision["revision"]["value"],
              "assessment": {key: {"value": record["value"]} for key,record in decision.items()},
              **contrast.conclusion(spec, decision, node)}
    require(len(encoded(report)) <= MAX_WIRE_BYTES, "Cohort review exceeds the receipt budget", node)
    return report


def describe(report):
    from ..guard_trace import describe_refusal
    policy = report["specification"]["cohort"]
    yield (f"Registered {policy['members']} members in {policy['groups']} groups. "
           f"{len(report['blocks'])} execution blocks. {report['issuance']}.")
    for row in report["blocks"]:
        yield (f"Members {row['first']} through {row['end']-1}  "
               f"prediction {row['result']['outcome']}  control {row['baseline']['outcome']}  "
               f"matched {row['matched']}")
        for role in ("result", "baseline"):
            if "alignment" in row[role]:
                position = row["first"] + row[role]["alignment"]["first_mismatch"]
                yield f"  {role} differs from the registered member order at offset {position}"
            if row[role]["diagnostic"]:
                yield "  "+role+"  "+str(row[role]["diagnostic"])
    if "refusal" in report:
        yield describe_refusal(report["refusal"])
    if report.get("comparison", {}).get("diagnostic"):
        yield "Comparison  "+str(report["comparison"]["diagnostic"])
    for row in report.get("scored_blocks", []):
        if not row["matched"]:
            yield f"Unmatched contribution at member {row['first']}"
            for role, record in row["receipts"].items():
                if record["diagnostic"]:
                    yield "  "+role+"  "+str(record["diagnostic"])
    for key,record in report.get("reduction", {}).items():
        if record["diagnostic"]:
            yield "Reduction  "+key+"  "+str(record["diagnostic"])
    if report["proposal"] is not None:
        yield "Proposed revision  "+str(report["proposal"])
    yield "The registered group count alone establishes neither independence nor statistical power."
