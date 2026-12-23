"""Compare submitted scientific answers with freshly computed, independently selected references."""
import re
from decimal import Decimal
from itertools import islice

from scicert.core.codec import decode, raw_digest
from scicert.core.errors import require
from scicert.numerics.closed_intervals import components
from scicert.numerics.rational import format_q, rational
from scicert.packages import CATALOG
from scicert.packages.answer_outputs import reference_endpoint
from . import compiler
from . import quantity_kinds
from .types import unit_info
from .modules import MAX_MODULES

TASK = "scicert-scientific-answer-task/1"
NATIVE_TASK = "scicert-scientific-answer-task/2"
SUBMISSION = "scicert-scientific-answers/1"
ASSESSMENT = "scicert-scientific-answer-comparison/1"
NATIVE_ASSESSMENT = "scicert-scientific-answer-comparison/2"


def _fields(value, keys, code):
    require(type(value) is dict and value.keys() == set(keys), code)


def _slots(slots, bindings, requests, request_bytes):
    require(type(slots) is dict and slots, "ANSWER_TASK_SLOTS")
    covered = set()
    resolved = {}
    documents = {}
    for name, slot in slots.items():
        require(type(name) is str and re.fullmatch(r"[A-Za-z_][A-Za-z0-9_]*", name)
                and type(slot) is dict, "ANSWER_TASK_SLOT")
        binding, operator, output = (slot.get(k) for k in ("binding", "operator", "output"))
        require(all(type(value) is str for value in (binding, operator, output))
                and binding in requests and binding in bindings and bindings[binding][0] == operator, "ANSWER_TASK_BINDING")
        selected = CATALOG.answer_outputs.get(operator, {}).get(output)
        require(selected is not None, "ANSWER_TASK_OUTPUT")
        fields = {"binding", "operator", "output"}
        if getattr(selected, "member_slot", ""):
            fields.add(selected.member_slot)
            selected.selected_member(slot)
        if getattr(selected, "secondary_slot", ""):
            fields.add(selected.secondary_slot)
            selected.secondary_member(slot)
        if (getattr(selected, "request_format", "") or getattr(selected, "time_datum_field", "")
                or getattr(selected, "request_unit_object", "")):
            if binding not in documents:
                raw = request_bytes.get(binding)
                require(type(raw) is bytes and raw_digest(raw) == requests[binding], "ANSWER_REFERENCE_BINDING")
                adopted = decode(raw)
                require(type(adopted) is dict and type(adopted.get("format")) is str, "ANSWER_TASK_OUTPUT_FORMAT")
                documents[binding] = adopted
        if getattr(selected, "request_format", ""):
            allowed = selected.request_format
            if isinstance(allowed, str):
                allowed = (allowed,)
            require(documents[binding]["format"] in allowed, "ANSWER_TASK_OUTPUT_FORMAT")
        if selected.kind == "interval_set":
            fields.add("criterion")
            require(slot.get("criterion") == "exact_interval_set", "ANSWER_TASK_INTERVAL_SET")
        if selected.kind == "exact_interval_union":
            fields.update(("criterion", "unit"))
            require(slot.get("criterion") == "exact_interval_union" and type(slot.get("unit")) is str and slot["unit"],
                    "ANSWER_TASK_INTERVAL_SET")
            selected.check_request_unit(documents[binding], slot["unit"])
        elif selected.kind == "outer_interval_union":
            fields.update(("criterion", "unit", "maximum_total_width"))
            require(slot.get("criterion") == "cover_outer_union" and type(slot.get("unit")) is str and slot["unit"]
                    and rational(slot.get("maximum_total_width")) >= 0, "ANSWER_TASK_OUTER_INTERVAL_UNION")
            selected.check_request_unit(documents[binding], slot["unit"])
        if selected.kind == "enclosure":
            criterion = "absolute_tolerance" if "absolute_tolerance" in slot else "maximum_width"
            fields.update(("unit", criterion))
            require(type(slot.get("unit")) is str and slot["unit"] and rational(slot.get(criterion)) >= 0,
                    "ANSWER_TASK_ENCLOSURE")
            require(not selected.unit or selected.unit == slot["unit"], "ANSWER_TASK_UNIT")
            if selected.request_unit_object:
                selected.check_request_unit(documents[binding], slot["unit"])
            if selected.kinds_field:
                fields.add("kinds")
                if selected.kind_arguments:
                    arguments = bindings[binding][1]
                    expected = quantity_kinds.to_wire(quantity_kinds.single(*(arguments[k] for k in selected.kind_arguments)))
                    if "kinds" in slot:
                        quantity_kinds.from_wire(slot["kinds"])
                    require(slot.get("kinds",expected) == expected, "ANSWER_TASK_KIND")
                    slot = {**slot,"kinds":expected}
                quantity_kinds.from_wire(slot.get("kinds"))
        if getattr(selected, "time_datum_field", ""):
            window = documents[binding].get("window")
            datum = window.get("time_datum") if type(window) is dict else None
            require(type(datum) is str and re.fullmatch(r"sha256:[0-9a-f]{64}", datum)
                    and slot.get("time_datum", datum) == datum, "ANSWER_TASK_TIME_DATUM")
            fields.add("time_datum")
            slot = {**slot, "time_datum": datum}
        _fields(slot, fields, "ANSWER_TASK_SLOT")
        covered.add(binding)
        resolved[name] = slot
    require(covered == set(requests), "ANSWER_TASK_COVERAGE")
    return resolved


def _native_policy(policy, requests, slots):
    _fields(policy, ("rule", "environment", "bindings"), "ANSWER_NATIVE_POLICY")
    require(policy["rule"] == "original-input-reference/v1", "ANSWER_NATIVE_POLICY")
    require(type(policy["environment"]) is str and re.fullmatch(r"sha256:[0-9a-f]{64}", policy["environment"]), "ANSWER_NATIVE_ENVIRONMENT")
    names = policy["bindings"]
    require(type(names) is list and names and type(requests) is dict and type(slots) is dict
            and all(type(s) is dict and all(type(s.get(k)) is str for k in ("binding", "operator", "output"))
                    for s in slots.values()),
            "ANSWER_NATIVE_BINDINGS")
    selected = {s["binding"] for s in slots.values()}
    require(all(type(n) is str and n in requests and n in selected for n in names)
            and len(set(names)) == len(names), "ANSWER_NATIVE_BINDINGS")
    return {**policy, "bindings": sorted(names)}


def read_answer_task(task, task_digest):
    """Check the separately supplied pin before using the task to select a reference verifier."""
    require(type(task) is bytes and raw_digest(task) == task_digest, "ANSWER_TASK_DIGEST")
    doc = decode(task)
    fields = {"format", "reference_source", "compilation", "checker_build", "source_packages", "requests", "slots"}
    require(type(doc) is dict and doc.get("format") in (TASK, NATIVE_TASK), "ANSWER_TASK")
    if doc["format"] == NATIVE_TASK:
        fields.add("native_reference")
    _fields(doc, fields, "ANSWER_TASK")
    if doc["format"] == NATIVE_TASK:
        policy = _native_policy(doc["native_reference"], doc["requests"], doc["slots"])
        require(policy == doc["native_reference"], "ANSWER_NATIVE_POLICY")
    return doc


def _native_recipes(doc, requests):
    from . import answer_reference_profiles as profiles

    adopted = {}
    for binding in doc["native_reference"]["bindings"]:
        raw = requests.get(binding)
        require(type(raw) is bytes and raw_digest(raw) == doc["requests"][binding], "ANSWER_REFERENCE_BINDING")
        request = decode(raw)
        require(type(request) is dict and type(request.get("format")) is str, "ANSWER_NATIVE_REQUEST")
        adopted[binding] = request
    plans = {}
    for name, slot in doc["slots"].items():
        binding = slot["binding"]
        if binding in adopted:
            operator, output = slot["operator"], slot["output"]
            request = adopted[binding]
            fmt = request["format"]
            native_format, claims = profiles.check_requested(operator, output, request)
            if binding not in plans:
                plans[binding] = {"finding": profiles.result_format(operator, fmt), "receipt": native_format,
                                  "required": set(), "when_available": {}}
            plans[binding]["required"].update(claims)
            plans[binding]["when_available"][name] = profiles.assessable_flags(operator, output, fmt)
    return plans


def _reference(artifact, requests, roster, slots, native_reference, request_bytes):
    from .scientific import _unchanged_checker_build
    science = artifact.get("scientific", {})
    require(type(science.get("bindings")) is list and not artifact["inputs"] and not artifact.get("foreign_bindings"),
            "ANSWER_REFERENCE_PROFILE")
    bindings = {}
    for item in science["bindings"]:
        op = CATALOG.operators.get(item["profile"])
        if op is not None:
            bindings[item["name"]] = op.qualified, item["value"]
    slots = _slots(slots, bindings, requests, request_bytes)
    doc = {"format": TASK, "reference_source": artifact["source_sha256"],
           "compilation": artifact["identity"], "checker_build": _unchanged_checker_build(),
           "source_packages": roster, "requests": requests, "slots": slots}
    if native_reference is not None:
        doc.update(format=NATIVE_TASK, native_reference=_native_policy(native_reference, requests, slots))
    return doc


def prepare_answer_task(source, slots, *, requests, dependencies=(), source_packages=(), source_package_policy=None,
                        native_reference=None):
    """Freeze questions, reference code, packages, requests, units and useful widths before scoring."""
    from .api import _workflow_sources
    raw, pinned, roster = _workflow_sources(source, dependencies, source_packages, source_package_policy)
    require(type(requests) is dict and all(type(k) is str and type(v) is bytes for k, v in requests.items()),
            "ANSWER_TASK_REQUESTS")
    artifact = compiler.compile_source(raw, dependencies=pinned)
    doc = _reference(artifact, {k: raw_digest(v) for k, v in requests.items()}, roster, slots, native_reference, requests)
    if native_reference is not None:
        _native_recipes(doc, requests)
    return compiler.canonical(doc)


def _source_intervals(value):
    require(value["kind"] == "array", "ANSWER_SUBMISSION_INTERVAL_SET")
    pairs = []
    for row in value["items"]:
        require(row["kind"] == "array" and len(row["items"]) == 2 and
                all(q["kind"] == "number" for q in row["items"]), "ANSWER_SUBMISSION_INTERVAL_SET")
        pairs.append([q["value"] for q in row["items"]])
    return pairs


def _source_answers(wire, slots):
    require(wire["kind"] == "record", "ANSWER_SUBMISSION_TYPE")
    _fields(wire["fields"], slots, "ANSWER_SUBMISSION_SLOTS")
    answers = {}
    for name, slot in slots.items():
        value = wire["fields"][name]
        if slot.get("criterion") == "exact_interval_set":
            answers[name] = _source_intervals(value)
        elif slot.get("criterion") in ("cover_outer_union", "exact_interval_union"):
            require(value["kind"] == "record", "ANSWER_SUBMISSION_TYPE")
            fields = value["fields"]
            labels = ("unit", "time_datum") if "time_datum" in slot else ("unit",)
            _fields(fields, (*labels, "intervals"), "ANSWER_SUBMISSION_OUTER_INTERVAL_UNION")
            require(all(fields[k]["kind"] == "string" for k in labels), "ANSWER_SUBMISSION_TYPE")
            answers[name] = {k: fields[k]["value"] for k in labels}
            answers[name]["intervals"] = _source_intervals(fields["intervals"])
        elif "kinds" in slot:
            point = "absolute_tolerance" in slot
            if point:
                fields = {"value":value}
            else:
                require(value["kind"] == "record", "ANSWER_SUBMISSION_TYPE")
                fields = value["fields"]
                _fields(fields, ("lower","upper"), "ANSWER_SUBMISSION_ENCLOSURE")
            axes, scale = unit_info(slot["unit"])
            amounts = {}
            for key, item in fields.items():
                require(item["kind"] == "quantity" and item.get("dimension") == list(axes), "ANSWER_SUBMISSION_TYPE")
                amounts[key] = format_q(rational(item["value"])/scale)
            first = next(iter(fields.values()))
            require(all(item.get("kinds") == first.get("kinds") for item in fields.values()), "ANSWER_SUBMISSION_KIND")
            answers[name] = {"unit":slot["unit"],"kinds":first.get("kinds",[]), **amounts}
        elif "unit" in slot:
            require(value["kind"] == "record", "ANSWER_SUBMISSION_TYPE")
            fields = value["fields"]
            numeric = ("value",) if "absolute_tolerance" in slot else ("lower", "upper")
            labels = ("unit", "time_datum") if "time_datum" in slot else ("unit",)
            _fields(fields, (*labels, *numeric), "ANSWER_SUBMISSION_ENCLOSURE")
            require(all(fields[k]["kind"] == "string" for k in labels) and
                    all(fields[k]["kind"] == "number" for k in numeric), "ANSWER_SUBMISSION_TYPE")
            answers[name] = {k: item["value"] for k, item in fields.items()}
        else:
            require(value["kind"] == "string", "ANSWER_SUBMISSION_TYPE")
            answers[name] = value["value"]
    return answers


def _submitted(submission, mode, task_digest, dependencies, slots):
    require(type(submission) is bytes, "ANSWER_SUBMISSION_BYTES")
    if mode == "data":
        require(not dependencies, "ANSWER_SUBMISSION_DEPENDENCIES")
        doc = decode(submission)
        _fields(doc, ("format", "task_sha256", "answers"), "ANSWER_SUBMISSION")
        require(doc["format"] == SUBMISSION and doc["task_sha256"] == task_digest, "ANSWER_SUBMISSION_TASK")
        return doc["answers"], None
    require(mode == "source", "ANSWER_SUBMISSION_FORMAT")
    # No reference measurements, verdicts, or host callbacks enter the submitted program.
    dependencies = tuple(islice(dependencies, MAX_MODULES))
    require(len(dependencies) < MAX_MODULES, "MODULE_RESOURCE_LIMIT")
    artifact = compiler.compile_source(submission, dependencies)
    require(not artifact.get("scientific") and not artifact.get("foreign_bindings") and not artifact["inputs"],
            "ANSWER_SUBMISSION_PROFILE")
    receipt = compiler.run_compiled(submission, artifact, dependencies=dependencies)
    require(receipt["outcome"] == "SUCCESS", "ANSWER_SUBMISSION_EXECUTION")
    require(compiler.replay_source(submission, receipt, dependencies=dependencies) == receipt, "ANSWER_SUBMISSION_REPLAY")
    return _source_answers(receipt["value"], slots), {
        "compilation": artifact["identity"], "module_lock": artifact["execution_plan"]["module_lock_sha256"],
        "execution": receipt["identity"],
    }


def _error_distance(value):
    # Two bounded rational times can yield a difference wider than Python's int-to-text limit.
    return f"{Decimal(value.numerator):f}/{Decimal(value.denominator):f}"


def _compare(slot, output, reference, answer):
    if output.kind in ("outer_interval_union", "exact_interval_union"):
        from scicert.packages.outer_interval_answers import compare
        return compare(slot, reference, answer)
    if output.kind == "interval_set":
        submitted = components(answer)
        if reference is None:
            return "UNASSESSABLE", "EXACT_ATTAINABLE_TARGET_SET_UNAVAILABLE", {}
        if components(reference) == submitted:
            return "MATCH", "EXACT_ATTAINABLE_TARGET_SET", {}
        return "MISMATCH", "DIFFERENT_ATTAINABLE_TARGET_SET", {}
    if output.kind == "category":
        require(type(answer) is str and answer, "ANSWER_SUBMISSION_CATEGORY")
        if reference is None:
            return "UNASSESSABLE", "NO_REFERENCE_DECISION", {}
        return ("MATCH", "EXACT_CATEGORY", {}) if answer == reference else ("MISMATCH", "DIFFERENT_CATEGORY", {})
    point = "absolute_tolerance" in slot
    fields = {"unit","value"} if point else {"unit","lower","upper"}
    if "kinds" in slot:
        fields.add("kinds")
    if "time_datum" in slot:
        fields.add("time_datum")
    _fields(answer, fields, "ANSWER_SUBMISSION_ENCLOSURE")
    require(reference["unit"] == slot["unit"], "ANSWER_TASK_UNIT")
    read_amount = reference_endpoint if output.time_datum_field or output.request_unit_object else rational
    if point:
        value = read_amount(answer["value"])
    else:
        low, high = read_amount(answer["lower"]), read_amount(answer["upper"])
        require(low <= high, "INTERVAL_ORDER")
    require(type(answer["unit"]) is str and answer["unit"], "ANSWER_SUBMISSION_UNIT")
    if "kinds" in slot:
        require(reference["kinds"] == slot["kinds"], "ANSWER_TASK_KIND")
        if answer["kinds"] != []:
            quantity_kinds.from_wire(answer["kinds"])
        if answer["kinds"] != reference["kinds"]:
            return "MISMATCH", "DIFFERENT_QUANTITY_KIND", {}
    if "time_datum" in slot:
        require(reference.get("time_datum") == slot["time_datum"], "ANSWER_TASK_TIME_DATUM")
        require(type(answer.get("time_datum")) is str and re.fullmatch(r"sha256:[0-9a-f]{64}", answer["time_datum"]),
                "ANSWER_SUBMISSION_TIME_DATUM")
        if answer["time_datum"] != reference["time_datum"]:
            return "MISMATCH", "DIFFERENT_TIME_DATUM", {}
    if answer["unit"] != reference["unit"]:
        return "MISMATCH", "DIFFERENT_UNIT", {}
    if reference["bounds"] is None:
        return "UNASSESSABLE", "NO_FINITE_REFERENCE_ENCLOSURE", {}
    left = reference_endpoint(reference["bounds"]["lower"])
    right = reference_endpoint(reference["bounds"]["upper"]) if reference["bounds"]["upper"] is not None else None
    if point:
        smallest = max(left - value, value - right if right is not None else 0, 0)
        largest = max(abs(value - left), abs(value - right)) if right is not None else None
        tolerance = rational(slot["absolute_tolerance"])
        metric = {"absolute_error_bounds": {"lower": _error_distance(smallest), "upper": _error_distance(largest) if largest is not None else None,
                                             "unit": slot["unit"]}}
        if largest is not None and largest <= tolerance:
            return "MATCH", "WITHIN_TOLERANCE_THROUGHOUT_REFERENCE", metric
        if smallest > tolerance:
            return "MISMATCH", "OUTSIDE_TOLERANCE_THROUGHOUT_REFERENCE", metric
        return "UNASSESSABLE", "REFERENCE_STRADDLES_TOLERANCE", metric
    width = rational(slot["maximum_width"])
    if right is None or right - left > width:
        return "UNASSESSABLE", "REFERENCE_EXCEEDS_ADOPTED_WIDTH", {}
    if high - low > width:
        return "MISMATCH", "ANSWER_EXCEEDS_ADOPTED_WIDTH", {}
    if low > left or high < right:
        return "MISMATCH", "ANSWER_DOES_NOT_ENCLOSE_REFERENCE", {}
    return "MATCH", "ENCLOSES_REFERENCE_WITHIN_ADOPTED_WIDTH", {}


def _slot_references(doc, results):
    references = {}
    for name, slot in doc["slots"].items():
        report = results[slot["binding"]]
        op = CATALOG.operators[slot["operator"]]
        require(report.get("request_sha256") == doc["requests"][slot["binding"]]
                and report.get("checker_build") == doc["checker_build"]
                and CATALOG.operators.get(report["language_binding"]["profile"]) == op, "ANSWER_REFERENCE_BINDING")
        output = CATALOG.answer_outputs[op.qualified][slot["output"]]
        finding = report[op.name]
        if report.get("status") == "RESOURCE_LIMIT" and finding.get("status") != "RESOURCE_LIMIT":
            # Some original package formats carry the limit only on the enclosing binding.
            finding = {**finding, "status": "RESOURCE_LIMIT"}
        reference = output.read(finding) if output.kind == "interval_set" else output.read(finding, slot=slot)
        references[name] = output, reference
    return references


def _available(output, reference):
    if output.kind == "outer_interval_union":
        return bool(reference and reference["intervals"])
    if output.kind == "exact_interval_union":
        return reference is not None and reference["intervals"] is not None
    return reference is not None and (output.kind != "enclosure" or reference["bounds"] is not None)


def _prove_references(doc, plans, references, results, source, dependencies, requests, attachments, installation):
    from .answer_reference_native import certify_reference

    proofs = {}
    for binding, plan in plans.items():
        report = results[binding]
        provenance = report["language_binding"]
        finding = report[CATALOG.operators[provenance["profile"]].name]
        require(finding["format"] == plan["finding"] and provenance["source_sha256"] == doc["reference_source"]
                and provenance["name"] == binding, "ANSWER_REFERENCE_BINDING")
        claims = set(plan["required"])
        for name, extra in plan["when_available"].items():
            if _available(*references[name]):
                claims.update(extra)
        proofs[binding] = certify_reference(
            source, dependencies, binding=binding, request=requests[binding], request_digest=doc["requests"][binding],
            attachments=attachments, finding=finding, module_lock=provenance.get("module_lock_sha256"),
            environment=doc["native_reference"]["environment"], checker_build=doc["checker_build"],
            installation=installation, required_claims=sorted(claims), expected_format=plan["receipt"])
    return proofs


def _assessment_status(rows):
    outcomes = {row["outcome"] for row in rows.values()}
    if "MISMATCH" in outcomes:
        return "MISMATCH"
    if "UNASSESSABLE" in outcomes:
        return "UNASSESSABLE"
    return "MATCH"


def assess_answers(source, *, task, task_digest, submission, submission_format, requests, attachments,
                   dependencies=(), source_packages=(), source_package_policy=None, submission_dependencies=(),
                   installation=None):
    """Recompute each reference using the original sources and the verification rule adopted in the task."""
    from .api import run_workflow, _workflow_sources, _run_resolved_workflow
    from .scientific import _unchanged_checker_build, _attachments

    doc = read_answer_task(task, task_digest)
    policy = doc.get("native_reference")
    if policy is None:
        require(installation is None, "ANSWER_NATIVE_POLICY_REQUIRED")
        workflow = run_workflow(source, requests=requests, attachments=attachments, dependencies=dependencies,
                                source_packages=source_packages, source_package_policy=source_package_policy)
    else:
        from scicert.core.lean_bridge import LeanInstallation
        require(type(installation) is LeanInstallation, "ANSWER_NATIVE_INSTALLATION")
        require(installation.proof_environment.identity == policy["environment"], "ANSWER_NATIVE_ENVIRONMENT")
        require(type(requests) is dict, "ANSWER_TASK_REQUESTS")
        requests = requests.copy()
        plans = _native_recipes(doc, requests)
        attachments = _attachments(attachments)
        raw, pinned, roster = _workflow_sources(source, dependencies, source_packages, source_package_policy)
        workflow = _run_resolved_workflow(raw, pinned, roster, source_package_policy=source_package_policy,
                                          requests=requests, attachments=attachments)
    layers = workflow["layers"]
    require(layers["execute"]["status"] == "SUCCESS" and layers["verify"]["status"] == "VERIFICATION_COMPLETED"
            and layers["replay"]["status"] == "REPLAYED", "ANSWER_REFERENCE_VERIFICATION")
    fresh = _reference(workflow["evidence"]["compilation"], workflow["request"]["verification_requests_sha256"],
                       workflow["source"].get("source_packages", []), doc["slots"], policy, requests)
    require(compiler.canonical(fresh) == compiler.canonical(doc), "ANSWER_REFERENCE_MISMATCH")
    answers, execution = _submitted(submission, submission_format, task_digest, submission_dependencies, doc["slots"])
    _fields(answers, doc["slots"], "ANSWER_SUBMISSION_SLOTS")
    results = workflow["evidence"]["verification"]["results"]
    references = _slot_references(doc, results)
    proofs = {}
    if policy is not None:
        proofs = _prove_references(doc, plans, references, results, raw, pinned, requests, attachments, installation)
    report_digests = {binding: compiler.digest(results[binding]) for binding in doc["requests"]}
    rows = {}
    for name, slot in doc["slots"].items():
        binding = slot["binding"]
        report = results[binding]
        finding = report[CATALOG.operators[slot["operator"]].name]
        output, reference = references[name]
        proof = proofs.get(binding)
        verdict, reason, metrics = _compare(slot, output, reference, answers[name])
        if proof is not None and proof["status"] != "CHECKED":
            verdict, reason, metrics = "UNASSESSABLE", "NATIVE_REFERENCE_" + proof["status"], {}
            reference = None
        elif report.get("status") == "RESOURCE_LIMIT":
            verdict, reason, metrics = "UNASSESSABLE", "REFERENCE_RESOURCE_LIMIT", {}
            diagnostic = finding.get("diagnostic")
            if isinstance(diagnostic, dict):
                metrics["diagnostic"] = diagnostic
            reference = None
        elif (output.kind == "enclosure" and reference["bounds"] is None
                and (proof is not None or output.request_format or output.unresolved_unit_from_slot)):
            verdict, reason, metrics = "UNASSESSABLE", "NO_FINITE_REFERENCE_ENCLOSURE", {}
        rows[name] = {"task_slot": slot, "request_sha256": report["request_sha256"],
                      "finding_sha256": report_digests[binding], "reference": reference, "submitted": answers[name],
                      "outcome": verdict, "reason": reason, **metrics}
        if proof is not None:
            rows[name]["native_reference_sha256"] = proof["identity"]
        if "result_kind" in finding:
            rows[name]["reference_result_kind"] = finding["result_kind"]
        if getattr(output, "result_kind_field", ""):
            phase = (finding.get(output.phase) or {}) if output.phase else finding
            if output.result_kind_field in phase:
                rows[name]["reference_query_result_kind"] = phase[output.result_kind_field]
    record = {"format": ASSESSMENT, "status": _assessment_status(rows), "task_sha256": task_digest, "submission_format": submission_format,
              "submission_sha256": raw_digest(submission), "submission_execution": execution,
              "reference_workflow": workflow["identity"], "reference_source": doc["reference_source"],
              "reference_compilation": doc["compilation"], "checker_build": doc["checker_build"], "slots": rows,
              "scope": "comparison-with-host-recomputed-package-findings", "scientific_qualification_established": False,
              "rsi_eligibility_established": False}
    if policy is not None:
        record.update(format=NATIVE_ASSESSMENT, scope="comparison-with-task-selected-reference-checks",
                      native_reference=policy, native_references=proofs)
    require(_unchanged_checker_build() == doc["checker_build"], "ANSWER_REFERENCE_BUILD")
    if source_package_policy is not None:
        require(source_package_policy.authorize(doc["source_packages"]) == doc["source_packages"],
                "ANSWER_REFERENCE_ADMISSION")
    return {**record, "identity": compiler.digest(record)}


def replay_answers(source, record, **options):
    """Rebuild from all originals and the host's independently selected task."""
    fresh = assess_answers(source, **options)
    require(compiler.canonical(record) == compiler.canonical(fresh), "ANSWER_REPLAY_MISMATCH")
    return fresh


def inspect_answers(record):
    """Read the recorded comparison without treating it as a fresh assessment."""
    require(type(record) is dict and record.get("format") in (ASSESSMENT, NATIVE_ASSESSMENT) and
            record.get("identity") == compiler.digest({k: v for k, v in record.items() if k != "identity"}),
            "ANSWER_RECORD_IDENTITY")
    slots = record.get("slots")
    require(type(slots) is dict and slots and all(
        type(row) is dict and row.get("outcome") in ("MATCH", "MISMATCH", "UNASSESSABLE") and
        type(row.get("reason")) is str and "submitted" in row and "reference" in row for row in slots.values()
    ) and record.get("status") in ("MATCH", "MISMATCH", "UNASSESSABLE"), "ANSWER_RECORD_FIELDS")
    summary = {"status": record["status"], "identity": record["identity"], "slots": slots,
               "record_only": True, "replay_performed": False}
    if record["format"] == NATIVE_ASSESSMENT:
        require(record["status"] == _assessment_status(slots), "ANSWER_RECORD_FIELDS")
        policy, proofs = record.get("native_reference"), record.get("native_references")
        require(type(proofs) is dict, "ANSWER_RECORD_NATIVE")
        slot_tasks = {k: row.get("task_slot") for k, row in slots.items()}
        require(_native_policy(policy, proofs, slot_tasks) == policy and set(policy["bindings"]) == proofs.keys(),
                "ANSWER_RECORD_NATIVE")
        for binding, proof in proofs.items():
            require(type(proof) is dict and proof.get("format") == "scicert-native-answer-reference/1"
                    and proof.get("status") in ("CHECKED", "RESOURCE_LIMIT", "UNRESOLVED")
                    and proof.get("identity") == compiler.digest({k: v for k, v in proof.items() if k != "identity"})
                    and proof.get("binding") == binding and proof.get("checker_build") == record.get("checker_build")
                    and proof.get("source_sha256") == record.get("reference_source")
                    and proof.get("proof_environment_sha256") == policy["environment"], "ANSWER_RECORD_NATIVE")
        for name, row in slots.items():
            proof = proofs.get(slot_tasks[name]["binding"])
            if proof is None:
                require("native_reference_sha256" not in row, "ANSWER_RECORD_NATIVE")
            else:
                require(row.get("native_reference_sha256") == proof["identity"]
                        and row.get("request_sha256") == proof.get("request_sha256"), "ANSWER_RECORD_NATIVE")
                if proof["status"] != "CHECKED":
                    require(row["outcome"] == "UNASSESSABLE" and row["reference"] is None
                            and row["reason"] == "NATIVE_REFERENCE_" + proof["status"], "ANSWER_RECORD_NATIVE")
        summary["native_references"] = proofs
    return summary
