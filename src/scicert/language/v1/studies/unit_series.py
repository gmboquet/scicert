"""One registered array of nested originals, paired executions and an authored reduction."""
from __future__ import annotations

import json

from scicert.core.codec import raw_digest

from ..ast import LanguageError
from ..compiler import MAX_WIRE_BYTES, _block_runner, compile_source, decode_value, digest
from ..guard_trace import GuardTrace, describe_refusal
from . import cohort, contrast, encoded, portable, tree_inputs
from .balance import require
from .workflow import literal


def _slices(raw, table, field, node):
    """Isolate singletons without normalizing numbers, duplicate keys or strings.

    Keep both sides of the object (including fields after the array). Pass
    every projected document through the ordinary typed decoder. This scan
    only records offsets and never selects scientific values or scores.
    """
    filename = table["file"]
    require(type(raw) is bytes and 0 < len(raw) <= portable.ASSET_LIMIT,
            f"Invalid series original {filename}", node)
    decoder = json.JSONDecoder(parse_int=str, parse_float=str, parse_constant=str)

    def skip(i):
        while i < len(text) and text[i] in " \n\r\t":
            i += 1
        return i

    def take(i, char):
        if text[i:i+1] != char:
            raise ValueError(f"expected {char} at character {i}")
        return skip(i+1)

    try:
        text = raw.decode("utf-8")
        i = skip(0)
        if field:
            i = take(i, "{")
            while True:
                name, i = decoder.raw_decode(text, i)
                i = take(skip(i), ":")
                if name == field:
                    break
                _, i = decoder.raw_decode(text, i)
                i = take(skip(i), ",")
        start = i+1
        i = take(i, "[")
        spans = []
        while True:
            require(len(spans) < cohort.MAX_BLOCKS, f"{filename} exceeds the unit budget", node)
            _, end = decoder.raw_decode(text, i)
            spans.append((i, end))
            i = skip(end)
            if text[i:i+1] == "]":
                break
            i = take(i, ",")
        prefix, suffix = text[:start].encode(), text[i:].encode()
    except (UnicodeError, ValueError, RecursionError) as exc:
        raise LanguageError("STUDY_JSON", f"{filename} invalid or empty series: {exc}", node.span) from exc

    def units():
        for j, (left, right) in enumerate(spans):
            part = prefix + text[left:right].encode() + suffix
            unit = {**table, "input": f"{table['input']} (unit {j+1})"}
            yield tree_inputs.decode_tree(part, unit, node)
    return len(spans), units


def _string_path(table, record, name, node):
    require(type(name) is str and 1 <= len(name.split(".")) <= tree_inputs.MAX_DEPTH,
            "Use a bounded identity field path", node)
    for field in name.split("."):
        require(field in record.get("fields", {}), f"Missing identity field {name}", node)
        record = table["types"][record["fields"][field]]
    require(record["kind"] == "String", f"Use a string identity for {name}", node)


def _identity(record, path):
    for name in path.split("."):
        record = record.fields[name]
    return record


def lower(node, spec, module, checked, after, originals):
    """Only the shared header and one contribution per unit can enter the reduction."""
    from .evidence_program import _induced

    policy = literal(node)
    fields = {"population", "header", "key", "roster", "contribution", "exclusive"}
    require(type(policy) is dict and policy.keys() == fields
            and all(type(policy[k]) is str for k in fields - {"exclusive"})
            and policy["population"].count(".") == 1, "Declare a complete nested series", node)
    population, field = policy["population"].split(".")
    require(set(spec["inputs"]) == {population} and len(spec["observations"]) == 1,
            "Use one registered original and one separate comparison array", node)
    comparison, targets = next(iter(spec["observations"].items()))
    table = spec["inputs"][population]
    require(all(t.get("format") == tree_inputs.FORMAT and not t.get("envelope") for t in (table, targets))
            and table["types"][0]["kind"] == "record" and targets["types"][0]["kind"] == "Array"
            and targets["types"][0]["length"] is None and "key" in targets,
            "Use a dated JSON header and a keyed JSON array of references", node)
    _string_path(targets, targets["types"][targets["types"][0]["items"]], targets["key"], node)
    root_fields = table["types"][0]["fields"]
    header, roster, label = (policy[k] for k in ("header", "roster", "contribution"))
    require(field in root_fields and header in root_fields and field != header,
            "Select distinct header and member fields", node)
    members = table["types"][root_fields[field]]
    require(members["kind"] == "Array" and members["length"] is None, "Use an open array of units", node)
    member = table["types"][members["items"]]
    _string_path(table, member, policy["key"], node)
    exclusive = policy["exclusive"]
    require(type(exclusive) is list and all(type(g) is list and g for g in exclusive),
            "List the fields with mutually exclusive original identities", node)
    for group in exclusive:
        for name in group:
            _string_path(table, member, name, node)

    decl = {d["name"]: d for d in module.declarations if d.kind in ("input", "let")}
    reserved = {"admissible", "result", "baseline", "assessment_phase", "comparable", "effect",
                "satisfied", "revision", spec.get("resolution")}
    require(len({header, roster, label}) == 3 and not reserved.intersection((header, roster, label))
            and all(n in decl and decl[n].kind == "let" for n in (header, roster, label))
            and decl[header].span.end <= decl[roster].span.start
            and decl[roster].span.end <= decl["admissible"].span.start
            and decl["comparable"].span.end <= decl[label].span.start
            and decl[label].span.end <= decl["effect"].span.start,
            "Declare the header, expected roster, admission, comparison and contribution in order", node)
    alias = decl[header]["value"]
    require(alias.kind == "field" and alias["name"] == header and alias["value"].kind == "name"
            and alias["value"]["name"] == population, "Bind the shared header directly from the original", alias)
    scope = checked.binding_types[header]
    require((scope.name in checked.records or scope.name in checked.enums) and scope.name.isascii()
            and not checked.structure_parameters[scope.name] and
            any(d.kind in ("record", "enum") and d["name"] == scope.name for d in module.declarations),
            "Give the shared header a concrete local type", node)
    ids = checked.binding_types[roster]
    require(ids.name == "Array" and ids.args[0].name == "String", "Return the ordered expected unit IDs", node)
    for key in ("result", "baseline"):
        cohort._array(checked, key, node)
    record = cohort._array(checked, label, node)
    require(record.name.isascii() and not checked.structure_parameters[record.name]
            and any(d.kind == "record" and d["name"] == record.name for d in module.declarations),
            "Use a local concrete record for the contribution", node)
    links = _induced(after, module.name+"@"+module.version, originals, (label, roster))
    require({comparison, "result", "baseline"} <= set(links[label])
            and label in links["effect"] and header in links[roster]
            and not set(links[roster]) & {"result", "baseline", spec["charter"]["edit"]},
            "Select the roster from the header before scoring paired predictions", node)

    # Recompile without any unprojected observations or member records.
    # An accidental read in the reducer is a source error even on a dead branch.
    removed = [population, comparison, "result", "baseline", "admissible", "comparable", roster, header]
    reduced = cohort._project(after, decl, removed, (header, f"input {header}: {scope.name};"))
    reduced = cohort._project(reduced, decl, [label], (label, f"input {label}: Array<{record.name}>;"))
    program = compile_source(reduced, originals)
    require(program["inputs"].keys() == {header, label}, "The reduction has unexpected inputs", node)
    spec["dependencies"].update({k: links[k] for k in (label, roster)})
    return {**policy, "reference": comparison, "maximum_members": cohort.MAX_BLOCKS,
            "unit_bytes": tree_inputs.MAX_BYTES, "file_bytes": portable.ASSET_LIMIT,
            "reduction": {"source_sha256": raw_digest(reduced), "compilation": program["identity"],
                          "lock_sha256": digest(program["lock"])}}, (reduced, program)


def _stage(pair, limits, dependencies, module):
    run = _block_runner(*pair, limits, dependencies)

    def call(inputs, key, guard=False):
        trace = GuardTrace() if guard else None
        try:
            receipt = run(inputs, key, guard=trace)
        except LanguageError as error:
            if "RESOURCE_LIMIT" not in error.code:
                raise
            receipt = dict(identity=None, compiled_identity=pair[1]["identity"], steps=None,
                           limits=vars(limits), outcome="RESOURCE_LIMIT", value=None,
                           diagnostic={"code": error.code, "message": error.message})
        summary = cohort._entry(receipt)
        if receipt["outcome"] == "SUCCESS":
            summary["value_sha256"] = digest(receipt["value"])
            if guard and not receipt["value"]["value"]:
                summary["refusal"] = trace.refusal(key, module.source, pair[0], dependencies,
                                                   pair[1]["lock"]["symbols"])
        return receipt, summary
    return call


def _usable(summary):
    return summary["outcome"] == "SUCCESS" and "refusal" not in summary


def _store(items, item, used, node):
    used += len(encoded(item))
    require(used <= MAX_WIRE_BYTES, "Series summaries exceed the receipt limit", node)
    items.append(item)
    return used


def _bounded(report, node):
    require(len(encoded(report)) <= MAX_WIRE_BYTES, "Series report exceeds the receipt limit", node)
    return report


def compute(module, study, asset, props, spec, predictor, evaluator, reduction, *, dependencies,
            issue_only, issued, proof_backend, prediction_lock, adoption):
    from .evidence_program import PROFILE, _certificate, _issue_base, _limits

    policy = spec["series"]
    node = props["series"]
    name, field = policy["population"].split(".")
    reference = policy["reference"]
    header, roster, label = (policy[k] for k in ("header", "roster", "contribution"))
    original, held = spec["inputs"][name], spec["observations"][reference]
    raw = asset(original["file"], props["inputs"])
    pins = {original["file"]: raw_digest(raw)}
    count, units = _slices(raw, original, field, props["inputs"])
    limits = _limits(spec["options"])
    predict = _stage(predictor, limits, dependencies, module)
    exclusive = [set() for _ in policy["exclusive"]]
    approval = None
    members, seen = [], set()
    size = 0
    for i, unit in enumerate(units()):
        item = unit.fields[field][0]
        key = _identity(item, policy["key"])
        require(key and key not in seen, f"Missing or duplicate identity at unit {i+1}", node)
        seen.add(key)
        for group, used in zip(policy["exclusive"], exclusive):
            for column in group:
                value = _identity(item, column)
                require(value and value not in used, f"Repeated or absent {column} at unit {i+1}", node)
                used.add(value)
        xs = {name: unit}
        row = {"id": key, "matched": False}
        registration, row["roster"] = predict(xs, roster)
        if _usable(row["roster"]):
            ordered = decode_value(registration["value"])
            require(len(ordered) == count and ordered[i] == key and
                    (approval is None or approval == ordered),
                    f"Missing, changed or reordered registration at unit {i+1}", node)
            approval = ordered
            _, row["admissible"] = predict(xs, "admissible", guard=True)
            if _usable(row["admissible"]):
                matched = True
                for binding in ("baseline", "result"):
                    receipt, _ = predict(xs, binding)
                    row[binding] = cohort._forecast(receipt, [key])
                    matched = matched and row[binding]["matched"]
                row["matched"] = matched
                if matched and proof_backend is not None:
                    row["proof"] = _certificate(predictor, xs, proof_backend, study, spec["options"],
                                                 dependencies, prediction_lock, forecast=receipt,
                                                 originals=pins, adoption=adoption)
        size = _store(members, row, size, node)

    ready = all(row["matched"] for row in members)
    base = _bounded({**_issue_base(module, spec), "command": "study", "profile": PROFILE,
            "specification": spec, "source_lines": {study["name"]: study.span.line},
            "use": spec["charter"]["decision"], "assets": pins, "units": members,
            "issuance": "prediction_only" if ready else "incomplete_prediction",
            "status": "INCONCLUSIVE", "proposal": None, "authority": "exposed-development-only",
            "eligible_for_training": False, "independent_improvement": False, "promotion_authorized": False,
            "proof": {"status": "OPEN", "scope": "independence, measurement support and joint reduction"}}, node)
    if issue_only:
        return base
    require(type(issued) is dict and encoded(issued) == encoded(base),
            "Match the complete registered issue and all controls before reading observations", node)
    if not ready:
        return base

    observations = asset(held["file"], props["observations"])
    pin = raw_digest(observations)
    require(pin not in pins.values(), "Duplicate original across series roles", node)
    n, references = _slices(observations, held, None, props["observations"])
    require(n == count, "Missing or surplus reference units", node)
    compare = _stage(evaluator, limits, dependencies, module)
    scores, combined = [], []
    report = {**base, "assets": {**pins, held["file"]: pin}, "issued_sha256": raw_digest(encoded(base)),
              "issuance": "incomplete_comparison", "comparisons": scores}
    contribution_bytes = 0
    for i, (unit, target, prior) in enumerate(zip(units(), references(), members, strict=True)):
        key = prior["id"]
        require(target[0].fields[held["key"]] == key, f"Changed reference at unit {i+1}", node)
        xs = {name: unit, reference: target}
        row = {"id": key, "matched": False}
        _, row["comparable"] = compare(xs, "comparable", guard=True)
        if _usable(row["comparable"]):
            for binding in ("result", "baseline"):
                _, row[binding] = compare(xs, binding)
            if all(_usable(row[k]) and row[k]["value_sha256"] == prior[k]["value_sha256"]
                   for k in ("result", "baseline")):
                contribution, row["contribution"] = compare(xs, label)
                values = cohort._rows(contribution, [key])
                if values is not None:
                    value = values[0]
                    contribution_bytes += len(encoded(value))
                    require(contribution_bytes <= MAX_WIRE_BYTES, "Keep the unit contributions compact", node)
                    combined.append(decode_value(value))
                    row.update(matched=True, contribution_sha256=digest(value), values=value)
                elif _usable(row["contribution"]):
                    # A successful computation can still return a foreign ID
                    # or silently omit a member. Preserve the original outcome.
                    row["contribution"]["alignment"] = cohort._forecast(contribution, [key])["alignment"]
            else:
                for binding in ("result", "baseline"):
                    summary = row[binding]
                    if _usable(summary) and summary["value_sha256"] != prior[binding]["value_sha256"]:
                        summary["issued_value_sha256"] = prior[binding]["value_sha256"]
        size = _store(scores, row, size, node)
    if len(combined) != count:
        # An unpaired contribution or runtime error alone leaves the
        # comparison incomplete. A false guard defeats joint support
        # even when another member also failed to compute.
        refused = [i for i, row in enumerate(scores, 1) if "refusal" in row["comparable"]]
        if refused:
            report.update(contrast.incomparable(
                f"Independent observation support failed for {len(refused)} of {count} units. "
                f"Inspect the comparable guard at unit {refused[0]} first."))
        return _bounded(report, node)

    # The shared header is copied from the same immutable prefix/suffix
    # for every unit. No full original is a parameter of this program.
    reduce = _stage(reduction, limits, dependencies, module)
    inputs = {header: unit.fields[header], label: tuple(combined)}
    names = ("effect", "satisfied", "revision") + contrast.extra(spec)
    summaries, findings = {}, {}
    report["reduction"] = summaries
    for binding in names:
        receipt, summaries[binding] = reduce(inputs, binding)
        if not _usable(summaries[binding]):
            return _bounded(report, node)
        findings[binding] = {"value": receipt["value"]}
    report.update(assessment=findings, issuance="exposed_assessment",
                  proposal=findings["revision"]["value"]["value"],
                  **contrast.conclusion(spec, findings, node))
    return _bounded(report, node)


def _summary(value, unit):
    from .evidence_focus import _scalar
    kind = value["kind"]
    if kind == "array":
        return f"{len(value['items'])} entries"
    if kind == "record":
        return ", ".join(f"{k} = {_summary(v, unit)}" for k,v in value["fields"].items()
                         if v["kind"] != "record") or value.get("type", "record")
    if kind == "enum":
        return value["case"]
    if kind in ("number", "quantity", "string", "bool") and unit is not None:
        return _scalar(value, unit)
    return str(value.get("value", kind))


def describe(report, unit=None):
    yield f"{len(report['units'])} registered units. {report['issuance']}."
    for group in ("units", "comparisons"):
        for i, row in enumerate(report.get(group, ())):
            if row["matched"] and i >= 8:
                continue
            yield f"{row['id']}  {group}  matched {row['matched']}"
            if "values" in row:
                yield "Contribution  "+_summary(row["values"], unit)
            for key, item in row.items():
                if not isinstance(item, dict):
                    continue
                if item.get("refusal"):
                    yield describe_refusal(item["refusal"])
                elif item.get("diagnostic"):
                    yield key+"  "+str(item["diagnostic"])
                elif "alignment" in item:
                    yield f"{key} must return one record with the registered ID for unit {i+1}"
                elif "issued_value_sha256" in item:
                    yield f"{key} differs from its issued value for unit {i+1}"
                elif item.get("members"):
                    fields = item["members"][0]["fields"]
                    yield key+"  "+_summary({"kind": "record", "fields": fields}, unit)
    if len(report["units"]) > 8:
        yield "Showing the first eight units and every unmatched unit. The receipt retains all units."
    for key, item in report.get("reduction", {}).items():
        if item.get("diagnostic"):
            yield key+"  "+str(item["diagnostic"])
    if report.get("assessment"):
        yield "Joint effect  "+_summary(report["assessment"]["effect"]["value"], unit)
        yield "Proposed revision  "+str(report["proposal"])
    yield "Independent approval, power and field applicability remain separate."
