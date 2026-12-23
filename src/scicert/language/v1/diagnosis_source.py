"""Diagnose a source without submitting a computation or opening study assets."""
from collections import defaultdict

from .ast import LanguageError, Node
from .checker import Checker
from .compiler import digest
from .diagnostic_report import finding, interval, report
from .modules import MAX_MODULES, MAX_SOURCE_BYTES, MAX_TOTAL_BYTES, source_digest
from .parser import parse

TIMING = {"INVESTIGATION_" + s for s in (
    "LAG", "FUTURE", "FORECAST", "ORIGIN", "INITIAL", "CLOCK", "SUPPORT", "OBSERVATION")}
CLAIM_SITES = {"requirement", "allocation", "error_budget", "assess", "ultimate", "revise"}


def _contains(node, span):
    return node.span.start <= span["start"] and span["end"] <= node.span.end


def _context(module, span):
    """Syntactic dependents are potential losses only, even for a failed type check."""
    from .source_review import _reachable

    block = next((d for d in module.declarations if _contains(d, span)), None)
    if block is None:
        return module.name, [], {}
    name = block.get("name", module.name)
    if block.get("category") != "investigation":
        nodes = {d["name"]: d for d in module.declarations if "name" in d.fields}
        users = defaultdict(set)
        for key, declaration in nodes.items():
            for parent in Checker.free_names(declaration) & nodes.keys():
                users[parent].add(key)
        claims = sorted(k for k in _reachable([name], users) if k in nodes and
                        nodes[k].get("category") in {"claim", "question", "study", "validation", "assurance"})
        return name, claims, {}
    members = {m["binding"]["name"]: m for m in block["members"]}
    failed = next((k for k, m in members.items() if _contains(m, span)), None)
    if failed is None:
        return name, [], {}
    users, claims = defaultdict(set), {}
    decisions = {m["binding"]["name"] for d in module.declarations
                 if d.get("category") == "question" and d["name"] == block["target"]["name"]
                 for m in d["members"] if m["role"] == "decision"}
    for key, member in members.items():
        call = member["value"]
        references = Checker.free_names(call)
        for parent in references & members.keys():
            users[parent].add(key)
        # An imported component can rename the decision port. Follow
        # the actual argument even if type checking stopped before expansion.
        if used := references & decisions:
            claims[key] = ", ".join(sorted(used))
        if call.kind == "call" and call["callee"].get("name") in CLAIM_SITES:
            claims.setdefault(key, key)
            for arg in call["arguments"]:
                if arg["name"] == "decision" and arg["value"].kind == "name":
                    claims[key] = arg["value"]["name"]
    reachable = _reachable([failed], users)
    return failed, sorted({claims[k] for k in reachable if k in claims}), {
        "dependent_members": sorted(reachable - {failed}), "claim_scope": "potential syntactic dependents"}


def _literal(module, span):
    """Recover only the author's literal, never infer a measurement from source."""
    stack = list(module.declarations)
    while stack:
        n = stack.pop()
        if isinstance(n, tuple):
            stack.extend(n)
        elif isinstance(n, Node) and _contains(n, span):
            if n.kind == "quantity":
                return n["text"], n["unit"]
            stack.extend(n.fields.values())
    return None


def _problem(problem, root, sources, *, stage=None):
    pin = problem.get("source_sha256", root)
    module = sources.get(pin)
    where, code = problem["span"], problem["code"]
    name, claims, extra = _context(module, where) if module else ("source", [], {})
    required = observed = None
    units = "unspecified"
    if stage == "parser":
        phase = "parser"
        alternatives = ["A malformed token at the indicated byte", "An incomplete preceding expression"]
        step = "Correct the first syntax error and parse the unchanged remainder before interpreting any claim."
    elif code in TIMING:
        phase = "evidence"
        alternatives = ["The declared support or time origin is wrong", "The observation was unavailable at issue"]
        step = ("Compare the signed event, support and receipt times with the original decision clock. "
                "Use an earlier admissible observation or leave the prediction unresolved.")
        if data := problem.get("time_comparison"):
            units = "UTC s"
            required = interval(None, data["issue"])
            observed = interval(data["observed"], data["observed"])
            name += " " + data["quantity"]
            extra["time_basis"] = "declared schedule"
    elif code.startswith(("MODULE_", "IMPORT_", "STUDY_LIBRARY", "SOURCE_PACKAGE_")):
        phase = "resolution"
        alternatives = ["Different source edition", "Missing or inconsistent dependency"]
        step = "Recover the declared original and compare its module, version and identity with the selected lock."
    elif any(key in code for key in ("EVIDENCE", "CUSTODY", "HELD", "EFFECT", "STUDY_CONTRACT",
                                     "VALIDATION", "AUTHORITY", "ROLE")):
        phase = "evidence"
        alternatives = ["An incompatible evidence role or support", "An incomplete study declaration"]
        step = "Check the evidence contract against the original record. Preserve the split and withhold unavailable data."
    else:
        phase = "type"
        alternatives = ["The declaration and use disagree", "The selected operation has a different domain"]
        step = "Compare the declared type and shape at the definition and the first invalid use."
        if "UNIT" in code or "DIMENSION" in code:
            alternatives = ["The quantity is expressed on another scale", "The equation combines incompatible dimensions"]
            step = ("Derive the units on each side, including the denominator and time support. "
                    "Convert from the documented calibration before changing the equation.")
    if module is not None and units == "unspecified" and (literal := _literal(module, where)):
        value, units = literal
        extra["written_quantity"] = {"value": value, "unit": units, "basis": "source literal"}
    return finding(code, phase, problem["message"], span=where, source_sha256=pin,
                   quantity=name, units=units, required=required, observed=observed,
                   claims=claims, alternatives=alternatives, next_step=step, evidence=extra,
                   related=problem.get("related", []))


def exclusions(graph, member, lineage, slots, availability, cutoff, subject):
    """Use prediction metadata alone. Never echo private clocks, locations or digests."""
    from .investigation_access import PRIVATE

    rows = {n["name"]: n for n in graph["nodes"]}
    affected = rows[member]
    claims = [affected["fields"].get("decision", member)]
    entries = []
    subject = digest({'inventory': subject, 'member': affected['identity']})
    sites = {}
    for node in rows.values():
        for read in node["reads"]:
            sites.setdefault(read["slot"], (node, read["field"]))
    for slot in sorted(lineage.slots):
        row, field = sites[slot]
        if slots[slot]["use"] in PRIVATE:
            continue
        own = availability[slot]
        reasons = sorted(key.rsplit(".", 1)[1]
                         for key in own.exclusions if key.rsplit(".", 1)[0] == slot)
        hidden = any(slots[k]["use"] in PRIVATE for k in own.slots)
        if slots[slot]["use"] == "develop":
            reasons.append("development_only")
        if not reasons and not hidden:
            continue
        stamp = None if hidden else own.latest
        issue = "ORIGINAL_EXCLUDED"
        alternatives = ["The record is incomplete", "The evidence fails the declared provenance or timing rule"]
        step = "Obtain the original, version and receipt from the custodian before reconsidering eligibility."
        if hidden or any("alias" in s for s in reasons):
            issue = "INELIGIBLE_LINEAGE"
            alternatives = ["A derived record shares a protected ancestor", "The separation of roles is undocumented"]
            step = "Trace ancestry independently. Exclude affected inputs and preserve the held split."
        elif "after_cutoff" in reasons:
            issue = "AFTER_CUTOFF"
            alternatives = ["Publication or delivery occurred too late", "The clock registration is wrong"]
            step = "Recover the signed delivery and publication times. Only a version available by issue is eligible."
        entries.append(finding(issue, "evidence", f"Cannot establish decision-time access for {slot}.",
                               source_sha256=row["source_sha256"], span=row["source_map"]["arguments"][field],
                               quantity=row["name"] + " availability", units="UTC s",
                               required=interval(None, cutoff),
                               observed=None if stamp is None else interval(stamp, stamp),
                               claims=claims, alternatives=alternatives, next_step=step,
                               evidence={"reasons": reasons, "member": member, "time_basis": "host metadata"},
                               related=[{"source_sha256": affected["source_sha256"], "span": affected["span"]}]))
    return report(affected["source_sha256"], entries, subject=subject)


def diagnose(source, *, dependencies=(), expected_lock=None):
    from .source_review import _SourceReview, _diagnostic
    from . import diagnosis_budgets, diagnosis_methods, diagnosis_premises
    from .studies.source_plan import inspect_study

    if type(source) is not bytes or isinstance(dependencies, (bytes, str)):
        raise TypeError("Supply the original source and dependency bytes")
    if len(source) > MAX_SOURCE_BYTES:
        raise LanguageError("MODULE_RESOURCE_LIMIT", "The source exceeds the module byte limit")
    root = source_digest(source)
    originals, imports = {}, []
    total = len(source)
    for raw in dependencies:
        if type(raw) is not bytes:
            raise TypeError("Supply dependency source bytes")
        total += len(raw)
        if len(imports) >= MAX_MODULES - 1 or len(raw) > MAX_SOURCE_BYTES or total > MAX_TOTAL_BYTES:
            raise LanguageError("MODULE_RESOURCE_LIMIT", "Too many dependency modules or source bytes")
        imports.append(raw)
    pins = [source_digest(d) for d in imports]
    for raw in (source, *imports):
        pin = source_digest(raw)
        try:
            originals[pin] = parse(raw)
        except LanguageError as error:
            problem = _diagnostic(error, {})
            problem["source_sha256"] = pin
            result = _problem(problem, root, originals, stage="parser")
            return report(root, [result], refused=True, dependencies=pins)
    module = originals[root]
    is_study = any(d.get("category") == "study" for d in module.declarations)
    entries = []
    try:
        if is_study:
            plan = inspect_study(source, dependencies=imports, expected_lock=expected_lock)
            entries.extend(diagnosis_premises.findings(plan))
            check = plan["static"]
            subject = plan["identity"]
        else:
            view = _SourceReview(source, tuple(imports), expected_lock)
            check = view.check
            subject = digest(view.lock)
    except LanguageError as error:
        problem = _diagnostic(error, {})
        entries.append(_problem(problem, root, originals))
        if is_study:
            entries.extend(diagnosis_premises.refusal(module, error))
        return report(root, entries, refused=True, dependencies=pins)
    if problem := check.get("diagnostic"):
        entries.append(_problem(problem, root, originals))
        return report(root, entries, subject=subject, refused=True, dependencies=pins)
    if graph := check.get("investigation"):
        subject = digest({"graph": graph["identity"], "closure": subject})
        entries.extend(diagnosis_methods.findings(graph))
        entries.extend(diagnosis_budgets.findings(graph))
    return report(root, entries, subject=subject, dependencies=pins)
