"""Grade a pair of checkpoint answers against the original guarded terminal trajectories."""
from scicert.core import wire_document_native
from scicert.core.codec import canonical, decode, raw_digest
from scicert.core.errors import require
from . import coupled_guarded_response_native as guarded
from . import joint_identification_native as joint
from .joint_identification_replay import paired_assessment_status

NAMESPACE = guarded.NAMESPACE
MODULE = "SciCert.UQ.CoupledGuardedDecision"
METHODS = [MODULE + "." + theorem for theorem in ("subset_sound", "disjoint_sound", "score_sound",
                                                    "verdict_sound", "certify")]
ORIGINAL_THEOREM = "originalGuardedDecision"
FLAG = "original_guarded_response_decision_utilities_kernel_checked"
BINDING = "GUARDED_DECISION_SOURCE_BINDING"
PROOF = "GUARDED_DECISION_ORIGINALS"
VERDICTS = {"within-acceptable-regions": "within", "outside-acceptable-regions": "outside",
            "excluded": "excluded", "unresolved": "unresolved"}


def _materials(decision, finding, budget):
    from scicert.policy import guarded_response_decisions as policy

    require(type(decision) is tuple and len(decision) == 2 and type(decision[0]) is bytes, BINDING)
    raw, arms = decision
    task = decode(raw, budget.limits)
    require(type(task) is dict and task.get("format") == policy.TASK and task.get("kind") == policy.KIND
            and "diagnostic" not in finding, BINDING)
    verdict = policy.verdict(task, finding) or "unresolved"
    require(verdict in VERDICTS, BINDING)
    status = "UNASSESSABLE" if verdict == "unresolved" else "SCORED"
    require(paired_assessment_status(arms) == status, BINDING)
    return raw, task, canonical(arms, budget.limits), verdict, status


def _marker(task_pin, packet_pin, verdict):
    return f"guardedDecisionInputs_{task_pin[7:]}_{packet_pin[7:]}_{verdict.replace('-', '_')}"


def _physical(lines, audits, fit):
    t = guarded.T
    source = f"({t}.sources {guarded.AT})"
    lines.extend([f"theorem guardedPhysical : {MODULE}.Physical {source} {t}.window {t}.guardRecord {t}.chart "
                  f"responseLaw {t}.aggregateReport.fit terminalRegionsAll := by",
                  "  constructor", "  · rintro y ⟨w,member,z,Y,path,actual⟩ bands reported",
                  "    exact (everyTerminalBranch w member z Y path y actual).2.1 bands reported"])
    if fit == "inhabited":
        lines.extend(["  · intro _", "    obtain ⟨w,m,z,Y,y,path,actual⟩ := inhabitedTerminal",
                      "    exact ⟨y,w,m,z,Y,path,actual⟩"])
    else:
        lines.extend(["  · intro h", f'    exact ((by decide +kernel : {t}.aggregateReport.fit ≠ "inhabited") h).elim'])
    if fit == "excluded":
        lines.extend(["  · intro _", f"    exact {t}.originalEmpty"])
    else:
        lines.extend(["  · intro h", f'    exact ((by decide +kernel : {t}.aggregateReport.fit ≠ "excluded") h).elim'])
    guarded._audit(lines, audits, "guardedPhysical")


def render(lines, audits, decision, finding, budget):
    raw, task, packet, verdict, _ = _materials(decision, finding, budget)
    for name, blob in (("decisionTask", raw), ("decisionArms", packet)):
        declarations, proofs = wire_document_native.render_document(name, blob, source_limit=lines.remaining)
        lines.extend(declarations)
        audits.extend(f"{NAMESPACE}.{p}" for p in proofs)
    t, child = guarded.T, guarded.CHILD
    bands = joint._list(guarded.polygon._band(b, budget) for b in task["acceptable_regions"])
    lines.append(f"def acceptableRegions : List (ℚ × ℚ) := {bands}")
    _physical(lines, audits, finding["fit_status"])
    identity = " ".join(joint._string(finding[k]) for k in ("model_digest", "physical_model", "target_id"))
    label = "." + VERDICTS[verdict]
    args = (f"{identity} {t}.chart {finding['steps']} {t}.window {t}.guardRecord {t}.threshold "
            f"({t}.registeredWorlds.map Prod.fst) responseLaw acceptableRegions {t}.aggregateReport.fit "
            f"terminalRegionsAll {label}")
    guarded._checked(lines, audits, "guardedDecisionScoresAccepted",
                     f"{MODULE}.checked decisionTaskValue requestValue decisionArmsValue {child}.originalValues {args} = true")
    sources = f"({t}.sources {guarded.AT})"
    lines.extend([f"theorem guardedDecisionSound : {MODULE}.Sound decisionTaskValue requestValue decisionArmsValue",
                  f"    {child}.originalValues {args} {sources} :=",
                  f"  {MODULE}.certify guardedPhysical guardedDecisionScoresAccepted",
                  f"theorem guardedDecisionMeaning : {MODULE}.Meaning {sources} {t}.window {t}.guardRecord {t}.chart",
                  f"    responseLaw acceptableRegions {label} := guardedDecisionSound.physical",
                  f"def decisionClaim (req fit : Value) (docs : {child}.Materials) : Prop :=",
                  "  ∃ task packet, Grammar.ByteDocument decisionTaskBytes task ∧ Grammar.ByteDocument decisionArmsBytes packet ∧",
                  f"    {MODULE}.Sound task req packet docs {args} ({t}.sources fit docs)",
                  f"theorem decisionOnOriginalFit : decisionClaim requestValue {guarded.AT} :=",
                  "  ⟨decisionTaskValue,decisionArmsValue,decisionTaskValid,decisionArmsValid,guardedDecisionSound⟩"])
    guarded._audit(lines, audits, "guardedDecisionMeaning")
    guarded._audit(lines, audits, "decisionOnOriginalFit")
    lines.extend([
        f"theorem {ORIGINAL_THEOREM} : ∃ req passage fit docs, Grammar.ByteDocument requestBytes req ∧",
        f"    Grammar.ByteDocument {t}.requestBytes passage ∧ Grammar.ByteDocument {child}.requestBytes fit ∧",
        f"    {child}.documentsMatch {child}.originalBytes docs ∧ {guarded.ORIGINALS}.passageRequest req = some passage ∧",
        f"    {t}.adopted passage = some ({finding['steps']},{t}.window) ∧ {guarded.passage.ORIGINALS}.setRequest? passage = some fit ∧",
        f"    {child}.roster docs = some () ∧ {t}.registered docs = some () ∧ {t}.displayChart docs = some {t}.chart ∧",
        f"    {guarded.passage.ORIGINALS}.readGuard passage {t}.chart = some ({t}.guardRecord,{t}.threshold) ∧",
        f"    {guarded.ORIGINALS}.response req {t}.chart.1 = some responseLaw ∧ {t}.documentedErrors fit docs ∧",
        f"    {t}.originalWorldPassages fit docs ∧ originalBranches fit docs ∧ decisionClaim req fit docs := by",
        f"  refine ⟨requestValue,{t}.requestValue,{child}.requestValue,{child}.originalValues,requestValid,",
        f"    {t}.requestValid,{child}.requestValid,?_,passageRequest,{t}.adoptedWindow,{t}.fitRequest,{child}.completeRoster,",
        f"    {t}.originalRoster,{t}.originalChart,{t}.originalGuard,registeredResponse,{t}.originalReadingErrors,",
        f"    {t}.originalPassages,checkedOriginalBranches,decisionOnOriginalFit⟩",
        "  " + "".join(f"apply List.Forall₂.cons ⟨rfl,{child}.doc{i}Valid⟩; " for i in range(len(finding["originals"])))
        + "exact List.Forall₂.nil",
    ])
    guarded._audit(lines, audits, ORIGINAL_THEOREM)
    marker = _marker(raw_digest(raw), raw_digest(packet), verdict)
    lines.append(f"theorem {marker} : decisionClaim requestValue {guarded.AT} := decisionOnOriginalFit")
    guarded._audit(lines, audits, marker)


def receipt(decision, finding, audits, budget):
    raw, _, packet, verdict, status = _materials(decision, finding, budget)
    task_pin, packet_pin = raw_digest(raw), raw_digest(packet)
    marks = (ORIGINAL_THEOREM, "decisionTaskValid", "decisionArmsValid", "guardedPhysical", "guardedDecisionMeaning",
             "guardedDecisionScoresAccepted", "decisionOnOriginalFit", _marker(task_pin, packet_pin, verdict))
    checked = set(audits)
    require(all(f"{NAMESPACE}.{name}" in checked for name in marks), PROOF)
    return {FLAG: True, "guarded_decision_status": verdict, "decision_assessment_status": status,
            "decision_task_sha256": task_pin, "decision_assessment_sha256": packet_pin}
