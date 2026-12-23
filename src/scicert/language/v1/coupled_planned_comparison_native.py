"""Replay the binary discrimination of two fitted physical worlds by a proposed instrument design."""
from scicert.core.errors import require
from scicert.evidence import coupled_history
from . import calibrated_posterior_native as polygon, coupled_history_native as flow
from . import coupled_planned_native as planned, joint_identification_native as joint

WORLDS = "SciCert.UQ.CoupledPlannedWorlds"
BINARY = "SciCert.UQ.CoupledBinaryDiscrimination"
ORIGINALS = "SciCert.UQ.CoupledPosteriorOriginals"
RESULT = coupled_history.PLANNED_COMPARISON_RESULT
SOURCE_IMPORTS = (*planned.SOURCE_IMPORTS, WORLDS)
MODULES = SOURCE_IMPORTS
METHODS = (*planned.METHODS, WORLDS + ".reconstructed_comparison", BINARY + ".total_variation",
           BINARY + ".observable_total_variation", BINARY + ".expected_balanced", BINARY + ".optimal", BINARY + ".best_rule",
           BINARY + ".attained", BINARY + ".separation_enclosed", BINARY + ".accuracy_enclosed")

_AUDITS = {
    "planned_world_pair_kernel_checked": ("plannedWorldPairFromOriginals",),
    "planned_world_discrimination_kernel_checked": ("plannedComparisonView", "plannedDiscriminationFromOriginals"),
    "optimal_binary_experiment_accuracy_kernel_checked": ("plannedComparisonView", "plannedDiscriminationFromOriginals"),
}


def emit(src, request):
    claims = planned.emit(src, request)
    f, lines = src.finding, src.lines
    pair = coupled_history.read_world_comparison(request)
    comparison = f["planned_world_comparison"]
    require(f["planned_world_preference_established"] is False and
            all(comparison[k] == pair[k] and pair[k] in f["histories"] for k in ("first", "second")), flow.BINDING)
    original_pair = "(" + ",".join(joint._string(pair[k]) for k in ("first", "second")) + ")"

    def optional_band(field):
        return polygon._optional(comparison[field], lambda value: polygon._band(value, src.budget))

    fields = [optional_band("first_interval_probability"), optional_band("second_interval_probability"),
              joint._string(comparison["first_result_kind"]), joint._string(comparison["second_result_kind"]),
              optional_band("separation"), optional_band("balanced_accuracy"), joint._string(comparison["result_kind"]),
              joint._string(comparison["status"])]
    lines.extend([
        "def plannedWorldPair (r : Value) (docs : Materials) := do",
        f"  let model ← docs.lookup {joint._string(src.model_id)}", f"  {ORIGINALS}.comparisonRegistration r model",
        f"def publishedPlannedPair : String × String := {original_pair}",
        f"def publishedDiscrimination : {WORLDS}.View := ⟨" + ",".join(fields) + "⟩",
        "def plannedComparison (r : Value) (docs : Materials) := do",
        "  let s ← study r docs", "  let pair ← plannedWorldPair r docs", f"  {WORLDS}.compare s insideRows outsideRows pair",
    ])
    for name, expression in (("plannedWorldPairFromOriginals", "plannedWorldPair {r} {d} = some publishedPlannedPair"),
                             ("plannedComparisonView", "plannedComparison {r} {d} = some publishedDiscrimination")):
        src.checked(name, expression.format(r="requestValue", d="originalValues"))
        claims.append((name, expression.format(r="r", d="docs")))

    lines.extend([
        "def plannedDiscrimination (r : Value) (docs : Materials) : Prop :=",
        "  ∀ s qs pair view, study r docs = some s → plannedRegistration r docs = some qs →",
        "    plannedWorldPair r docs = some pair → plannedComparison r docs = some view →",
        f"    {WORLDS}.Sound s (posteriorWorld r docs) qs publishedPlanWidths insideRows outsideRows pair view",
        "theorem plannedDiscriminationFromOriginals : plannedDiscrimination requestValue originalValues := by",
        "  intro s qs pair view hs hq hp hv",
        "  have experiment := (plannedExperimentFromOriginals s qs hs hq).posterior.experiment",
        f"  have selected : {WORLDS}.compare s insideRows outsideRows pair = some view := by",
        "    simpa [plannedComparison,hs,hp] using hv",
        f"  exact {WORLDS}.reconstructed_comparison experiment selected",
    ])
    src.audit("plannedDiscriminationFromOriginals")
    claims.append(("plannedDiscriminationFromOriginals", "plannedDiscrimination r docs"))
    return claims


def receipt(audits):
    base = planned.receipt(audits)
    require(all(f"{flow.NAMESPACE}.{name}" in audits for group in _AUDITS.values() for name in group), flow.BINDING)
    return {**base, **dict.fromkeys(_AUDITS, True)}
