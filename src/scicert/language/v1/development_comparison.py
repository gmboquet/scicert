"""Private, local native development. No blind host, remote caller, or independent authority."""
from __future__ import annotations

from pathlib import Path
from time import monotonic_ns, process_time_ns

from ...campaign.resource_ledger import ResourceLedger
from ...campaign.resources import Usage
from ...campaign.revision_history import RevisionHistory
from ...campaign.self_revision import ARMS, DevelopmentJudge, Review, RevisionDriver
from ...core.errors import VerificationError, require
from .ast import LanguageError
from .compiler import canonical, digest
from .revision_study import allocation, judgment, prepare, signal, values

LIMITS = {"independently_reviewed": False, "assessment_opened": False, "transfer_established": False,
          "editor_improvement_established": False, "promotion_authorized": False}


def _store(folder, name, raw):
    with (folder / name).open("xb") as stream:
        stream.write(raw)


def _selected(folder, bundle):
    if folder is None:
        return
    with (Path(folder)/"selection.json").open("rb") as source:
        require(source.read(len(bundle.selection)+1) == bundle.selection, "NATIVE_SELECTION_CHANGED")


class _Meter:
    def __init__(self):
        self.start = process_time_ns()

    def __call__(self):
        now = process_time_ns()
        charge = (now - self.start + 999_999)//1_000_000
        self.start = now
        return Usage(cpu_ms=charge)


def _review(bundle, parent, entry, generation):
    if entry.candidate is None:
        return ("REJECT", False, True), {"reason": entry.status}
    original = values(parent, bundle.sites)
    try:
        revised = values(entry.candidate, bundle.sites)
    except VerificationError as error:
        if error.code != "NATIVE_SCALAR":
            raise
        return ("REJECT", False, True), {"reason":"outside the declared scalar edit class"}
    outcome, record, cost = bundle.call("compare", before=original, after=revised, generation=generation)
    return judgment(outcome), {**record, "computation": cost}


def _judge(bundle, study, generation, history, reviews):
    def inspect(context, parent, entries):
        answers = []
        for ordinal, entry in enumerate(entries):
            start = process_time_ns()
            tick = monotonic_ns()
            outcome, body = _review(bundle, parent, entry, generation[0])
            record = {"generation": generation[0], "ordinal": ordinal, "proposal": entry.identity,
                      "context": context, "original": parent.identity, "detail": body}
            usage = {"cpu_ns": process_time_ns()-start, "wall_ns": monotonic_ns()-tick,
                     "review_opportunities": 1, "review_invocations": int("binding" in body),
                     "external_calls": 0}
            history.append("adjudication", {**record, "usage": usage}, canonical(record), canonical(usage))
            reviews.append({"proposal": entry.identity, "outcome": outcome[0],
                            "admissible": outcome[1], "veto": outcome[2], "receipt": digest(record),
                            "cost": usage, "detail": body})
            answers.append(Review(context, entry.identity, *outcome, digest(record), digest(usage)))
        return tuple(answers)
    return DevelopmentJudge(study.judge, study.screening, inspect)


def _diagnoses(bundle, history):
    signals = []
    for g in (0,1):
        for n in range(16):
            result, event, cost = bundle.call("diagnose", generation=g, ordinal=n)
            history.append("diagnosis", {**event, "cost": cost}, canonical(event))
            signals.append(signal(result, event))
    return signals


def _study(folder, bundle, history):
    signals = _diagnoses(bundle, history)
    study, plan = allocation(bundle, signals)
    adoption = digest(study.manifest(plan))
    # Reject incomplete permutation strata before any producer gets an opportunity.
    for g in range(2):
        for i in range(16):
            study.prompt("permuted", g, i, study.editor.identity)
    history.append("fixed", {"study": study.manifest(plan), "allocation": plan.manifest,
                             "local_selection": adoption})
    resources = ResourceLedger(folder/"resources.db", plan)
    summaries, paired = {}, {}
    for arm in ARMS:
        reviews, generations, generation = [], [], [0]
        judge = _judge(bundle, study, generation, history, reviews)
        runner = RevisionDriver(folder/(arm+".db"), study, resources, arm=arm,
                                adoption=adoption, judge=judge)
        for g in (0, 1):
            generation[0] = g
            start = len(reviews)
            step = runner.advance(clock=monotonic_ns, measure=_Meter())
            attempts = reviews[start:]
            require([r["proposal"] for r in attempts] == [digest(p) for p in step["proposals"]],
                    "NATIVE_REVIEW_ORDER")
            chosen = step["selection"]["proposal"]
            if arm in ("A","B"):
                # Request IDs differ by arm. Compare the resulting edits, in
                # order, on exactly the same parent and slot, without scores.
                key = (step["target"],g)
                sequence = [(p["patch"],p["status"],p["candidate"]) for p in step["proposals"]]
                if arm == "A":
                    paired[key] = sequence
                elif key in paired:
                    require(sequence == paired[key], "NATIVE_ORDER")
            details = next((row["detail"] for row in attempts if row["proposal"] == chosen), None)
            version = runner.version(g+1)
            summary = {"generation":g+1, "producer":step["proposer"], "parent":step["target"],
                       "retained": step["retained"], "decision": step["selection"]["disposition"],
                       "selected": chosen, "decision_evidence": details, "attempted":len(attempts),
                       "judgments": [r["outcome"] for r in attempts],
                       "vetoes": sum(int(r["veto"]) for r in attempts),
                       "next_producer": version.identity, "code": version.manifest["code"],
                       "state": version.manifest["memory"], "artifact": step["next_target"],
                       "review_cpu_ns":sum(r["cost"]["cpu_ns"] for r in attempts)}
            generations.append(summary)
            history.append("generation", {"arm":arm, **summary}, version.source, version.memory)
        trace = runner.trace()
        require(all(s["accounting_complete"] or not s["proposals"] for s in trace["lineage"]["transitions"]),
                "NATIVE_CHARGES")
        summaries[arm] = {"history":runner.head, "generations":generations,
                          "selection_records":[r["body"] for r in trace["events"] if r["kind"]=="review"],
                          "successive_edits":trace["lineage"]["successive_self_edits"]}
    audit = resources.snapshot(include_unused=True)
    require(audit["complete"], "NATIVE_CHARGES")
    history.append("closed", {"ledger":audit["head"], "study":adoption}, canonical(audit))
    return {"study":adoption, "arms":summaries, "ledger":audit["head"],
            "slots":len(audit["slots"]), "proposal_calls":sum(s["spent"]["tool_calls"] for s in audit["slots"]),
            "allocated_cpu_ms_used":sum(s["spent"]["cpu_ms"] for s in audit["slots"])}


def develop(source, *, dependencies=(), record, selected=None, freeze_only=False):
    """Compile only for a freeze or create one new private development history.

    A selected directory is a local equality constraint. It cannot authenticate
    a reviewer, confirm observation times, or give access to a protected asset.
    """
    start, tick = process_time_ns(), monotonic_ns()
    bundle = prepare(source, dependencies)
    _selected(selected, bundle)
    folder = Path(record)
    folder.mkdir(mode=0o700, exist_ok=False)
    _store(folder, "selection.json", bundle.selection)
    originals = (bundle.original, *bundle.dependencies, bundle.assessor.source, bundle.compiled,
                 bundle.editor.source, bundle.editor.memory, bundle.artifact.source, bundle.selection)
    history = RevisionHistory(folder/"development.db", {"selection":bundle.identity,
                              "purpose":"freeze" if freeze_only else "development"}, originals=originals)
    base = {"format":"scicert-native-development-result/1", "selection":bundle.identity,
            "previous_selection_required": selected is not None, **LIMITS}
    try:
        if freeze_only:
            result = {**base, "status":"LOCAL_SELECTION", "attempts":0}
        else:
            result = {**base, "status":"DEVELOPMENT_ONLY", **_study(folder,bundle,history)}
        result.update(history=history.head, total_cpu_ns=process_time_ns()-start,
                      wall_ns=monotonic_ns()-tick)
        _store(folder,"result.json",canonical(result))
        return result
    except (OSError, LanguageError, VerificationError) as exc:
        # Never resume a partial experiment in a fresh slot of the same register.
        _store(folder,"interrupted.json",canonical({**base, "status":"INTERRUPTED", "head":history.head,
               "diagnostic":getattr(exc,"code","IO_ERROR"), "cpu_ns":process_time_ns()-start,
               "wall_ns":monotonic_ns()-tick}))
        raise
