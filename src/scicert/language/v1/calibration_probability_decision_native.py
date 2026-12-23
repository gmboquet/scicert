"""Bind both checkpoint answers to one adopted probability and its original posterior range."""
from scicert.core import wire_document_native
from scicert.core.codec import canonical, decode, raw_digest
from scicert.core.errors import require
from scicert.core.lean_source import kernel_decision
from scicert.evidence import calibration_chronology_refinement as refined, calibration_mixture_posterior as mixture

from . import calibration_mixture_family_native as family
from .joint_identification_replay import paired_assessment_status


MODULE = "SciCert.UQ.CalibrationProbabilityDecision"
METHODS = [MODULE + "." + name for name in ("score_sound", "verdict_sound", "certify")]
FLAG = "original_probability_range_decision_utilities_kernel_checked"
BINDING = "PROBABILITY_DECISION_SOURCE_BINDING"
PROOF = "PROBABILITY_DECISION_ORIGINALS"
NAMESPACE = "SciCertCalibrationProbabilityRange"
ORIGINAL_THEOREM = "originalProbabilityDecision"
CHRONOLOGY_MODULE = "SciCert.UQ.CalibrationChronologyDecision"
CHRONOLOGY_METHODS = [MODULE + ".score_sound", *(CHRONOLOGY_MODULE + "." + name for name in ("verdict_sound", "certify"))]
CHRONOLOGY_THEOREM = "originalJointChronologyProbabilityDecision"
REFINED_THEOREM = "originalRefinedJointChronologyProbabilityDecision"
SCORES_AUDIT = "probabilityDecisionScoresAccepted"
VERDICTS = {"attainable", "excluded", "undefined", "unresolved"}


def _materials(decision, finding, budget):
    from scicert.policy import probability_range_decisions as policy

    require(type(decision) is tuple and len(decision) == 2 and type(decision[0]) is bytes, BINDING)
    original, arms = decision
    packet = canonical(arms, budget.limits)
    task = decode(original, budget.limits)
    require(type(task) is dict and task.get("format") == policy.TASK
            and task.get("kind") == policy.KIND and "diagnostic" not in finding
            and task.get("reference_digest") == finding["protocol_digest"] and task.get("target_id") == finding["target_id"], BINDING)
    verdict = policy.verdict(task, finding) or "unresolved"
    status = "UNASSESSABLE" if verdict == "unresolved" else "SCORED"
    require(verdict in VERDICTS and paired_assessment_status(arms) == status, BINDING)
    return original, task, packet, verdict, status


def _marker(task_pin, packet_pin, verdict):
    return f"probabilityDecisionInputs_{task_pin[7:]}_{packet_pin[7:]}_{verdict}"


def _bind_documents(lines, audits, decision, request, finding, budget, namespace):
    original, task, packet, verdict, _ = _materials(decision, finding, budget)
    require(task.get("posterior_request") == decode(request, budget.limits), BINDING)
    for name, blob in (("decisionTask", original), ("decisionArms", packet)):
        declarations, proofs = wire_document_native.render_document(name, blob, source_limit=lines.remaining)
        lines.extend(declarations)
        audits.extend(f"{namespace}.{proof}" for proof in proofs)
    return verdict, _marker(raw_digest(original), raw_digest(packet), verdict)


def render(lines, audits, decision, request, finding, budget):
    from .calibration_mixture_attainment_native import MODULE as range_module

    verdict, marker = _bind_documents(lines, audits, decision, request, finding, budget, NAMESPACE)
    protocol, target = (family.joint._string(finding[k]) for k in ("protocol_digest", "target_id"))
    base, prior, sources = family.CHILD, family.NAMESPACE, family.base.SOURCES
    checker = f"{MODULE}.checked decisionTaskValue requestValue decisionArmsValue {protocol} {target} q rows selector .{verdict} = true"
    lines.extend([
        "theorem probabilityDecisionScoresAccepted : " + checker + " := " + kernel_decision(checker, BINDING),
        f"def probabilityDecisionClaim (r baseReq : Value) (docs : {base}.Materials) : Prop :=",
        "  ∃ task packet, Grammar.ByteDocument decisionTaskBytes task ∧ Grammar.ByteDocument decisionArmsBytes packet ∧",
        f"  ∀ e a b, {sources}.Represents ({base}.cells baseReq docs q) e a b →",
        f"    {MODULE}.Sound task r packet {protocol} {target} q rows selector quantity .{verdict} e a b",
        f"theorem originalDecisionClaim : probabilityDecisionClaim requestValue {base}.requestValue {base}.originalValues := by",
        "  refine ⟨decisionTaskValue,decisionArmsValue,decisionTaskValid,decisionArmsValid,?_⟩",
        "  intro e a b original",
        f"  have bounds := {sources}.rowBounds _ {base}.certifiedCells e a b original",
        f"  exact {MODULE}.certify ({family.MODULE}.sound q rows {prior}.originalFamilyRoster e a b bounds)",
        "    (physicalRange e a b original) probabilityDecisionScoresAccepted",
        f"theorem {ORIGINAL_THEOREM} : ∃ req familyReq baseReq docs, Grammar.ByteDocument requestBytes req ∧",
        f"    Grammar.ByteDocument {prior}.requestBytes familyReq ∧ Grammar.ByteDocument {base}.requestBytes baseReq ∧",
        f"    {range_module}.baseRequest req = some familyReq ∧",
        f"    {family.MODULE}.baseRequest familyReq = some baseReq ∧ {base}.documentsMatch {base}.originalBytes docs ∧",
        f"    {base}.registered baseReq docs = some q ∧ {range_module}.readQuery req = some selector ∧",
        f"    (∃ e a b, {sources}.Represents ({base}.cells baseReq docs q) e a b) ∧ probabilityDecisionClaim req baseReq docs := by",
        f"  exact ⟨requestValue,{prior}.requestValue,{base}.requestValue,{base}.originalValues,requestValid,",
        f"    {prior}.requestValid,{base}.requestValid,adoptedFamily,{prior}.originalFamilyRequest,{base}.originalDocuments,",
        f"    {base}.originalRegistration,registeredSelector,{sources}.exists_original _ {base}.certifiedCells {base}.distinctKeys,",
        "    originalDecisionClaim⟩",
        f"theorem {marker} : probabilityDecisionClaim requestValue {base}.requestValue {base}.originalValues := originalDecisionClaim"])
    for name in ("probabilityDecisionScoresAccepted", ORIGINAL_THEOREM, marker):
        lines.append(f"#print axioms {name}")
        audits.append(f"{NAMESPACE}.{name}")


def render_chronology(lines, audits, decision, request, finding, budget):
    from . import calibration_chronology_native as science

    paired = finding["format"] == refined.RESULT
    driver = science
    if paired:
        from . import calibration_chronology_refinement_native as driver
    namespace, theorem = driver.NAMESPACE, REFINED_THEOREM if paired else CHRONOLOGY_THEOREM
    verdict, marker = _bind_documents(lines, audits, decision, request, finding, budget, namespace)
    protocol, target = (family.joint._string(finding[k]) for k in ("protocol_digest", "target_id"))
    inputs = "publishedRoster publishedRows publishedPriors"
    result = f"{inputs} rangeReport .{verdict}"
    checker = f"{CHRONOLOGY_MODULE}.checked decisionTaskValue requestValue decisionArmsValue {protocol} {target} {result} = true"
    driver._checked(lines, audits, SCORES_AUDIT, checker)
    lines.extend([
        "def probabilityDecisionClaim (req : Value) (docs : Materials) : Prop :=",
        "  ∃ task packet, Grammar.ByteDocument decisionTaskBytes task ∧ Grammar.ByteDocument decisionArmsBytes packet ∧",
        "  ∀ measure, represents req docs measure →",
        f"    {CHRONOLOGY_MODULE}.Sound task req packet {protocol} {target} {inputs} measure rangeQuery rangeReport .{verdict}",
        "theorem originalDecisionClaim : probabilityDecisionClaim requestValue originalValues := by",
        "  refine ⟨decisionTaskValue,decisionArmsValue,decisionTaskValid,decisionArmsValid,?_⟩",
        "  intro measure physical",
        "  have bounds := physical.2" if paired else
        f"  have bounds := {science.SOURCES}.row_bounds _ publishedRoster publishedRows originalCellRoster measure physical",
        f"  have adjusted := {science.FAMILY}.sound {inputs} measure validPriorTables familyWeights bounds",
        f"  have range := {science.RANGE}.sound {inputs} measure adjusted rangeQuery rangeAnchors rangeReport rangeBoundsChecked",
        f"  exact {CHRONOLOGY_MODULE}.certify adjusted range {SCORES_AUDIT}",
    ])
    common = [
        "    documentsMatch originalBytes docs ∧ declared req docs = some (publishedRoster,publishedPriors) ∧",
        "    (registered req docs).map (fun q => q.family) = some true ∧ originalRows req docs ∧",
        "    (registered req docs).bind (fun q => q.probabilityQuery) = some rangeQuery ∧",
        "    (∃ measure, represents req docs measure) ∧ probabilityDecisionClaim req docs := by",
    ]
    if paired:
        coarse, fine = map(driver._scope, refined.PHASES)
        lines.extend([
            f"theorem {theorem} : ∃ req a b docs, Grammar.ByteDocument requestBytes req ∧",
            f"    Grammar.ByteDocument {coarse}.requestBytes a ∧ Grammar.ByteDocument {fine}.requestBytes b ∧",
            f"    {coarse}.originalBytes = originalBytes ∧ {fine}.originalBytes = originalBytes ∧ requested req = some (a,b) ∧",
            *common,
            f"  exact ⟨requestValue,{coarse}.requestValue,{fine}.requestValue,originalValues,requestValid,",
            f"    {coarse}.requestValid,{fine}.requestValid,rfl,rfl,meshPair,originalsMatch,parentRegistration,familyRequested,",
            "    originalCellRoster,rangeRequested,sharedMeasure,originalDecisionClaim⟩",
        ])
    else:
        lines.extend([
            f"theorem {theorem} : ∃ req docs, Grammar.ByteDocument requestBytes req ∧",
            *common,
            "  refine ⟨requestValue,originalValues,requestValid,originalsMatch,parentRegistration,familyRequested,",
            "    originalCellRoster,rangeRequested,?_,originalDecisionClaim⟩",
            f"  apply {science.SOURCES}.all_original _ _ (by decide)",
            "  intro row member",
            "  obtain ⟨input,bound,valid,_,_⟩ := originalCellRoster row member",
            "  exact ⟨input,bound,valid⟩",
        ])
    lines.append(f"theorem {marker} : probabilityDecisionClaim requestValue originalValues := originalDecisionClaim")
    for name in (theorem, marker):
        lines.append(f"#print axioms {name}")
        audits.append(f"{namespace}.{name}")


def receipt(decision, finding, audits, budget):
    original, _, packet, verdict, status = _materials(decision, finding, budget)
    task_pin, packet_pin = raw_digest(original), raw_digest(packet)
    marker = _marker(task_pin, packet_pin, verdict)
    namespace, theorem = NAMESPACE, ORIGINAL_THEOREM
    if finding["format"] == mixture.CHRONOLOGY_RESULT:
        from . import calibration_chronology_native as science
        namespace, theorem = science.NAMESPACE, CHRONOLOGY_THEOREM
    elif finding["format"] == refined.RESULT:
        from . import calibration_chronology_refinement_native as driver
        namespace, theorem = driver.NAMESPACE, REFINED_THEOREM
    require(all(f"{namespace}.{name}" in audits for name in (theorem, SCORES_AUDIT, marker)), PROOF)
    return {FLAG: True, "decision_task_sha256": task_pin, "decision_assessment_sha256": packet_pin,
            "decision_assessment_status": status, "probability_decision_status": verdict}
