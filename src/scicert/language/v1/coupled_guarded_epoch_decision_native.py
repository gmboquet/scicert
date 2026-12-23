"""Prove paired classification against the dated guarded history opened by GeoLean."""
from scicert.core.codec import canonical, decode, raw_digest
from scicert.core.errors import require
from scicert.policy import guarded_epoch_decisions as policy

from . import coupled_guarded_epoch_native as epoch
from . import coupled_guarded_epoch_readout_native as readout
from .coupled_guarded_decision_native import VERDICTS
from .joint_identification_replay import paired_assessment_status


MODULE = "SciCert.UQ.CoupledGuardedEpochDecision"
METHODS = [MODULE + "." + theorem for theorem in ("verdict_sound", "certify")]
FLAG = "original_guarded_epoch_decision_utilities_kernel_checked"
STATUS = "guarded_epoch_decision_status"
BINDING = "GUARDED_EPOCH_DECISION_SOURCE_BINDING"
SCIENCE_FLAGS = (
    "original_epoch_observations_kernel_checked", "original_reading_date_intersection_kernel_checked",
    "original_joint_epoch_fit_kernel_checked", "original_joint_acquisition_support_kernel_checked",
    "original_conditioned_terminal_regions_kernel_checked", "original_conditioned_acquisition_age_kernel_checked",
)


def _materials(decision, finding, budget):
    require(type(decision) is tuple and len(decision) == 2 and type(decision[0]) is bytes
            and "diagnostic" not in finding, BINDING)
    raw, arms = decision
    task = decode(raw, budget.limits)
    verdict = policy.verdict(task, finding) or "unresolved"
    status = "UNASSESSABLE" if verdict == "unresolved" else "SCORED"
    require(paired_assessment_status(arms) == status, BINDING)
    return raw, task, canonical(arms, budget.limits), verdict, status


def _marker(task_pin, packet_pin, verdict):
    return f"guardedEpochDecisionInputs_{task_pin[7:]}_{packet_pin[7:]}_{VERDICTS[verdict]}"


def science_flags(finding):
    if finding.get("format") == epoch.evidence.READOUT_RESULT:
        return (*SCIENCE_FLAGS, readout.CLAIM, epoch.POST_RESET_CLAIM, epoch.GUARD_DATE_CLAIM)
    return SCIENCE_FLAGS


def _physical(lines, audits, quantity, fit, regions):
    at, scale = epoch.AT, epoch.SCALE
    if quantity == "terminal-state":
        actual = f"{epoch.MODULE}.Post (fun a x => ∃ e ∈ roster, epochPair fit docs e.1 a x) {scale} sensors y"
    else:
        acquired, kind, aggregate = (("acquiredAt", "date", "Dates") if quantity == "acquisition-age" else
                                      ("acquiredState", "readout", "Readouts"))
        actual = f"∃ e ∈ {kind}Roster, {acquired} fit docs e.1 y"
    lines.extend([f"def decisionActual (fit : Value) (docs : {epoch.CHILD}.Materials) (y : ℝ) : Prop := {actual}",
                  f"theorem decisionPhysical : {MODULE}.Physical (decisionActual {at}) fitStatus {regions} := by",
                  "  constructor"])
    if quantity != "terminal-state":
        physical = "AcquisitionDate" if kind == "date" else "AcquisitionState"
        lines.extend(["  · intro y actual bands reported",
                      f"    exact ({kind}LocationAll y actual).1 bands reported"])
        if fit == "inhabited":
            lines.extend(["  · intro _", f"    obtain ⟨e,mem,a,h⟩ := attained{physical}",
                          "    exact ⟨a,e,mem,h⟩"])
        else:
            lines.extend(["  · intro h", '    exact ((by decide +kernel : fitStatus ≠ "inhabited") h).elim'])
        if fit == "excluded":
            enclosed = "conditionedAcquisitionDates" if kind == "date" else "conditionedAcquisitionState"
            lines.extend(["  · intro _ a h", f"    have covered := {enclosed} a h",
                          f"    have empty : all{aggregate} = [] := by decide +kernel", "    rw [empty] at covered",
                          "    exact (show False from covered)"])
        else:
            lines.extend(["  · intro h", '    exact ((by decide +kernel : fitStatus ≠ "excluded") h).elim'])
    else:
        lines.extend(["  · intro y actual bands reported",
                      "    exact (jointEpochFit.published y actual).1 bands reported",
                      "  · exact jointEpochFit.inhabited", "  · exact jointEpochFit.empty"])
    epoch._audit(lines, audits, "decisionPhysical")


def render(lines, audits, decision, finding, budget):
    raw, task, packet, verdict, _ = _materials(decision, finding, budget)
    for name, blob in (("decisionTask", raw), ("decisionArms", packet)):
        epoch.obs._capture(lines, audits, name, blob, epoch.NAMESPACE)
    bands = epoch.obs._bands(task["acceptable_regions"], budget)
    lines.append(f"def acceptableRegions : List (ℚ × ℚ) := {bands}")
    quantity, roster_regions = {"acquisition-age": (".acquisitionAge", "allDates"),
                                "terminal-state": (".terminalState", "terminalRegions"),
                                "acquisition-state": (".acquisitionState", "allReadouts")}[task["quantity"]]
    regions = f"({epoch.SENSOR}.publishedRegions fitStatus {roster_regions})"
    _physical(lines, audits, task["quantity"], finding["fit_status"], regions)
    identity = " ".join(epoch.joint._string(finding[k]) for k in ("model_digest", "physical_model", "target_id"))
    t, child, at = epoch.T, epoch.CHILD, epoch.AT
    arguments = (f"{identity} {t}.chart {quantity} {finding['steps']} {t}.window {t}.guardRecord {t}.threshold "
                 f"({t}.registeredWorlds.map Prod.fst) {epoch.G}.responseLaw acceptableRegions fitStatus {regions} "
                 f".{VERDICTS[verdict]}")
    epoch._checked(lines, audits, "decisionScoresAccepted",
                   f"{MODULE}.checked decisionTaskValue requestValue decisionArmsValue {child}.originalValues {arguments} = true")
    lines.extend([f"theorem guardedEpochDecisionSound : {MODULE}.Sound decisionTaskValue requestValue decisionArmsValue",
                  f"    {child}.originalValues {arguments} (decisionActual {at}) :=",
                  f"  {MODULE}.certify decisionPhysical decisionScoresAccepted",
                  f"def decisionClaim (req fit : Value) (docs : {child}.Materials) : Prop :=",
                  "  ∃ task packet, Grammar.ByteDocument decisionTaskBytes task ∧ Grammar.ByteDocument decisionArmsBytes packet ∧",
                  f"    {MODULE}.Sound task req packet docs {arguments} (decisionActual fit docs)",
                  f"theorem decisionOnOriginalFit : decisionClaim requestValue {at} :=",
                  "  ⟨decisionTaskValue,decisionArmsValue,decisionTaskValid,decisionArmsValid,guardedEpochDecisionSound⟩"])
    epoch._audit(lines, audits, "guardedEpochDecisionSound")
    epoch._audit(lines, audits, "decisionOnOriginalFit")
    marker = _marker(raw_digest(raw), raw_digest(packet), verdict)
    lines.append(f"theorem {marker} : decisionClaim requestValue {at} := decisionOnOriginalFit")
    epoch._audit(lines, audits, marker)
    return "decisionClaim req fit docs", "decisionOnOriginalFit"


def receipt(decision, finding, audits, budget):
    raw, task, packet, verdict, status = _materials(decision, finding, budget)
    task_pin, packet_pin = raw_digest(raw), raw_digest(packet)
    names = (epoch.ORIGINAL_THEOREM, "decisionTaskValid", "decisionArmsValid", "decisionPhysical",
             "decisionScoresAccepted", "guardedEpochDecisionSound", "decisionOnOriginalFit",
             _marker(task_pin, packet_pin, verdict))
    if task["quantity"] == "acquisition-state":
        names += tuple(readout.required_audits(finding))
    require(all(f"{epoch.NAMESPACE}.{name}" in audits for name in names), BINDING)
    return {FLAG: True, STATUS: verdict, "decision_assessment_status": status,
            "decision_quantity": task["quantity"], "decision_unit": task["unit"],
            "decision_task_sha256": task_pin, "decision_assessment_sha256": packet_pin}
