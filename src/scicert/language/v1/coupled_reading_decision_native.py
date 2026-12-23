"""Bind both checkpoint arms to one adopted reading-conflict decision and its physical proof."""
from scicert.core import wire_document_native
from scicert.core.codec import canonical, decode
from scicert.core.errors import require

from . import coupled_reading_subset_native as subset
from . import joint_identification_native as joint

MODULE = "SciCert.UQ.CoupledReadingDecision"
METHODS = [f"{MODULE}.{name}" for name in ("score_sound", "score_none_iff", "unresolved_no_utility",
                                           "resolved_schedule", "certify", "certify_unresolved")]
BINDING = "COUPLED_READING_DECISION_NATIVE_BINDING"


def emit(src, task_bytes, arms):
    """Append the original task and the canonical assessment packet to the existing study."""
    from .coupled_history_native import NAMESPACE

    require(type(task_bytes) is bytes and type(arms) is dict and arms.keys() == {"baseline", "candidate"}, BINDING)
    task = decode(task_bytes, src.budget.limits)
    require(type(task) is dict and task.get("format") == "scicert-identification-decision-task/5"
            and task.get("kind") == "classify-reading-conflict" and task.get("reference_digest") == src.wrapper,
            BINDING)
    report = src.finding.get("reading_conflict")
    require(type(report) is dict and type(report.get("world")) is str and report["world"] in src.laws
            and type(report.get("status")) is str and report["status"] in subset.VERDICTS
            and src.finding.get("status") == "OPEN"
            and src.finding.get("result_kind") in ("exact-attainable-set", "outer-enclosure")
            and "diagnostic" not in src.finding, BINDING)
    missing = report["status"] == "unresolved"
    for arm in arms.values():
        require(type(arm) is dict and arm.keys() == {"answer", "criterion_satisfied", "task_utility"}
                and type(arm["answer"]) is dict and type(arm["criterion_satisfied"]) is bool, BINDING)
        if missing:
            require(arm["criterion_satisfied"] is False and arm["task_utility"] is None, BINDING)
        else:
            require(type(arm["task_utility"]) is str, BINDING)
    for name, raw in (("decisionTask", task_bytes), ("decisionArms", canonical(arms, src.budget.limits))):
        src.budget.tick()
        lines, theorems = wire_document_native.render_document(name, raw, source_limit=src.lines.remaining)
        src.lines.extend(lines)
        src.audits.extend(f"{NAMESPACE}.{theorem}" for theorem in theorems)

    wrapper = joint._string(src.wrapper)
    model = joint._string(src.model_id)
    wrapper_value = src.names[src.wrapper] + "Value"
    model_value = src.names[src.model_id] + "Value"
    world = joint._string(report["world"])
    if missing:
        checker, statement, method, category = "missingChecked", "MissingSound", "certify_unresolved", ""
    else:
        checker, statement, method = "checked", "Sound", "certify"
        category = " ." + subset.VERDICTS[report["status"]]
    src.checked("readingDecisionScoresAccepted",
                f"{MODULE}.{checker} decisionTaskValue requestValue {wrapper_value} {model_value} decisionArmsValue "
                f"{wrapper} {model} readingSubsetReview {world}{category} = true")
    src.lines.extend([
        "def readingDecisionClaim (r : Value) (docs : Materials) : Prop :=",
        "  ∃ task packet wrapper model, Grammar.ByteDocument decisionTaskBytes task ∧",
        "    Grammar.ByteDocument decisionArmsBytes packet ∧",
        f"    docs.lookup {wrapper} = some wrapper ∧ docs.lookup {model} = some model ∧",
        f"    {MODULE}.{statement} task r wrapper model packet {wrapper} {model} readingSubsetReview",
        f"      {world} (readingSubsetWorld r docs){category}",
        "theorem originalReadingDecision : readingDecisionClaim requestValue originalValues := by",
        f"  exact ⟨decisionTaskValue,decisionArmsValue,{wrapper_value},{model_value},decisionTaskValid,",
        "    decisionArmsValid,rfl,rfl,",
        f"    {MODULE}.{method} ({subset.MODULE}.Review.sound readingSubsetChecked) readingDecisionScoresAccepted⟩",
    ])
    src.audit("originalReadingDecision")
    return [("originalReadingDecision", "readingDecisionClaim r docs")]
