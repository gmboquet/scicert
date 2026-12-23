"""Bind two recorded checkpoint utilities to one original physical threshold passage."""
from scicert.core import wire_document_native
from scicert.core.codec import canonical, decode, raw_digest
from scicert.core.errors import require

from . import coupled_threshold_worlds as worlds
from . import joint_identification_native as joint
from .joint_identification_replay import paired_assessment_status

MODULE = "SciCert.UQ.CoupledThresholdDecision"
METHODS = [MODULE + ".score_sound", MODULE + ".certify"]
NAMESPACE = worlds.NAMESPACE
FLAG = "original_threshold_passage_decision_utilities_kernel_checked"
BINDING = "THRESHOLD_DECISION_SOURCE_BINDING"
PROOF = "THRESHOLD_DECISION_ORIGINALS"
ORIGINAL_THEOREM = "originalThresholdDecision"
VERDICTS = {"attainment-enclosed": "enclosed", "no-attainment": "absent", "mixed-attainment": "mixed",
            "excluded": "excluded", "unresolved": "unresolved"}


def _materials(decision, finding, budget):
    from scicert.policy import threshold_passage_decisions as policy

    require(type(decision) is tuple and len(decision) == 2 and type(decision[0]) is bytes, BINDING)
    original, arms = decision
    task = decode(original, budget.limits)
    require(type(task) is dict and task.get("format") == policy.TASK and task.get("kind") == policy.KIND
            and "diagnostic" not in finding, BINDING)
    verdict = policy.verdict(task, finding) or "unresolved"
    require(verdict in VERDICTS and finding.get("passage_status") == verdict, BINDING)
    status = "UNASSESSABLE" if verdict == "unresolved" else "SCORED"
    require(paired_assessment_status(arms) == status, BINDING)
    return original, canonical(arms, budget.limits), verdict, status


def _marker(task_pin, packet_pin, verdict):
    return f"thresholdDecisionInputs_{task_pin[7:]}_{packet_pin[7:]}_{verdict.replace('-', '_')}"


def _meaning(lines, audits, finding, verdict, budget):
    cls = "." + VERDICTS[verdict]
    lines.append(f"theorem thresholdDecisionMeaning : {MODULE}.Meaning (sources {worlds.AT}) "
                 f"window above threshold aggregateReport {cls} := by")
    if verdict == "attainment-enclosed":
        band = worlds.polygon._band(finding["first_attainment_time_bounds"], budget)
        lines.extend([f"  refine ⟨witnessedFirstHit,{band},rfl,?_⟩",
                      "  intro w h z Y path",
                      "  exact (everyFirstHit w h z Y ((everyOriginalFit w h z Y).mpr path)).2.2 _ rfl"])
    elif verdict == "no-attainment":
        lines.extend(["  refine ⟨originalInhabited,?_⟩", "  intro w h z Y path",
                      "  exact (everyFirstHit w h z Y ((everyOriginalFit w h z Y).mpr path)).2.1 rfl"])
    elif verdict == "mixed-attainment":
        lines.append("  exact ⟨witnessedFirstHit,witnessedAbsence⟩")
    elif verdict == "excluded":
        lines.append("  exact originalEmpty")
    else:
        lines.append("  exact True.intro")
    worlds.audit(lines, audits, "thresholdDecisionMeaning")


def render(lines, audits, decision, finding, budget):
    original, packet, verdict, _ = _materials(decision, finding, budget)
    for name, blob in (("decisionTask", original), ("decisionArms", packet)):
        declarations, proofs = wire_document_native.render_document(name, blob, source_limit=lines.remaining)
        lines.extend(declarations)
        audits.extend(f"{NAMESPACE}.{p}" for p in proofs)
    _meaning(lines, audits, finding, verdict, budget)
    child = worlds.CHILD
    query = " ".join(joint._string(finding[k]) for k in ("model_digest", "physical_model", "target_id"))
    specs = (f"{query} chart {finding['steps']} window guardRecord threshold "
             f"(registeredWorlds.map Prod.fst) aggregateReport .{VERDICTS[verdict]}")
    worlds.checked(lines, audits, "thresholdDecisionScoresAccepted",
                   f"{MODULE}.checked decisionTaskValue requestValue decisionArmsValue {child}.originalValues {specs} = true")
    lines.extend([
        f"def thresholdDecisionClaim (req fit : Value) (docs : {child}.Materials) : Prop :=",
        "  ∃ task packet, Grammar.ByteDocument decisionTaskBytes task ∧ Grammar.ByteDocument decisionArmsBytes packet ∧",
        f"    {MODULE}.Sound task req packet docs {specs} (sources fit docs)",
        f"theorem decisionOnOriginalFit : thresholdDecisionClaim requestValue {worlds.AT} := by",
        "  exact ⟨decisionTaskValue,decisionArmsValue,decisionTaskValid,decisionArmsValid,",
        f"    {MODULE}.certify thresholdDecisionMeaning thresholdDecisionScoresAccepted⟩",
        f"theorem {ORIGINAL_THEOREM} : ∃ req fit docs, Grammar.ByteDocument requestBytes req ∧",
        f"    Grammar.ByteDocument {child}.requestBytes fit ∧ {child}.documentsMatch {child}.originalBytes docs ∧",
        f"    adopted req = some ({finding['steps']},window) ∧ {worlds.ORIGINALS}.setRequest? req = some fit ∧",
        f"    {child}.roster docs = some () ∧ registered docs = some () ∧ displayChart docs = some chart ∧",
        f"    {worlds.ORIGINALS}.readGuard req chart = some (guardRecord,threshold) ∧",
        "    originalWorldPassages fit docs ∧ thresholdDecisionClaim req fit docs := by",
        f"  refine ⟨requestValue,{child}.requestValue,{child}.originalValues,requestValid,{child}.requestValid,?_,",
        f"    adoptedWindow,fitRequest,{child}.completeRoster,originalRoster,originalChart,originalGuard,",
        "    originalPassages,decisionOnOriginalFit⟩",
        "  " + "".join(f"apply List.Forall₂.cons ⟨rfl,{child}.doc{i}Valid⟩; "
                       for i in range(len(finding["originals"]))) + "exact List.Forall₂.nil",
    ])
    worlds.audit(lines, audits, ORIGINAL_THEOREM)
    marker = _marker(raw_digest(original), raw_digest(packet), verdict)
    lines.append(f"theorem {marker} : thresholdDecisionClaim requestValue {worlds.AT} := decisionOnOriginalFit")
    worlds.audit(lines, audits, marker)


def receipt(decision, finding, audits, budget):
    original, packet, verdict, status = _materials(decision, finding, budget)
    task_pin, packet_pin = raw_digest(original), raw_digest(packet)
    marks = (ORIGINAL_THEOREM, "thresholdDecisionScoresAccepted", "thresholdDecisionMeaning",
             "decisionTaskValid", "decisionArmsValid", _marker(task_pin, packet_pin, verdict))
    checked = set(audits)
    require(all(f"{NAMESPACE}.{name}" in checked for name in marks), PROOF)
    return {FLAG: True, "passage_decision_status": verdict, "decision_assessment_status": status,
            "decision_task_sha256": task_pin, "decision_assessment_sha256": packet_pin}
