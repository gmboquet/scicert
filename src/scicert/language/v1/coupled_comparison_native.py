"""Bind an observed interval comparison and updated physical world probabilities to original sources."""
from scicert.core.errors import require
from scicert.evidence import coupled_history
from . import calibrated_posterior_native as polygon, coupled_censored_native as censored
from . import coupled_history_native as flow, joint_identification_native as joint

COMPARISON = "SciCert.UQ.CoupledCensoredComparison"
WORLDS = "SciCert.UQ.CoupledCensoredWorldWeights"
RESULT = coupled_history.COMPARISON_RESULT
SOURCE_IMPORTS = (*censored.SOURCE_IMPORTS, COMPARISON, WORLDS)
MODULES = SOURCE_IMPORTS
METHODS = (*censored.METHODS, COMPARISON + ".fitted_event_probability", COMPARISON + ".relative_weight_increases",
           COMPARISON + ".reconstructed_comparison", WORLDS + ".zero_weight_band", WORLDS + ".tag_probability", WORLDS + ".reconstructed_worlds")

_AUDITS = {
    "original_world_comparison_registration_kernel_checked": ("originalComparisonPair",),
    "coarsened_world_probability_enclosures_kernel_checked": (
        "originalUpdatedWorlds", "originalUpdatedWorldHull", "originalUpdatedWorldKind", "comparedWorldsFromOriginals"),
    "observed_interval_world_comparison_kernel_checked": ("originalComparisonView", "originalComparisonKinds", "comparedWorldsFromOriginals"),
}


def emit(src, request):
    claims = censored.emit(src, request)
    finding, lines, budget = src.finding, src.lines, src.budget
    pair = coupled_history.read_world_comparison(request)
    view = finding["world_comparison"]
    names = [pair[key] for key in ("first", "second")]
    require(all(name in finding["histories"] for name in names) and
            all(view[key] == pair[key] for key in ("first", "second")), flow.BINDING)

    def band(value):
        return polygon._band(value, budget)

    def world_bands(value):
        return polygon._optional(value, lambda bands: polygon._quoted_map(bands, band))

    published_pair = "(" + ",".join(map(joint._string, names)) + ")"
    intervals = [polygon._optional(view[key], band) for key in ("first_interval_probability", "second_interval_probability")]
    published_view = "⟨" + ",".join([*intervals, joint._string(view["status"])]) + "⟩"
    kinds = "(" + ",".join(joint._string(view[key]) for key in ("first_result_kind", "second_result_kind")) + ")"
    priors = polygon._quoted_map(finding["posteriors"], lambda p: world_bands(p["coarsened_posterior"]["world_probabilities"]))
    hull = world_bands(finding["coarsened_world_probabilities_over_priors"])
    kind = joint._string(finding["coarsened_world_result_kind"])
    model, wrapper, target = map(joint._string, (src.model_id, src.wrapper, finding["target_id"]))

    lines.extend([
        "def comparisonPair (r : Value) (docs : Materials) := do",
        f"  let model ← docs.lookup {model}", f"  {COMPARISON}.registration r model",
        f"def publishedComparisonPair : String × String := {published_pair}",
        f"def publishedComparisonView : {COMPARISON}.View := {published_view}",
        "def comparisonView (r : Value) (docs : Materials) := do",
        "  let s ← study r docs", "  let pair ← comparisonPair r docs",
        f"  {COMPARISON}.compare s publishedCensorRows pair",
        "def comparisonKinds (r : Value) (docs : Materials) := do",
        "  let s ← study r docs", "  let pair ← comparisonPair r docs",
        f"  {COMPARISON}.publishedKinds s publishedCensorRows pair",
        f"def publishedUpdatedWorlds : {WORLDS}.Reports := {priors}",
        f"def publishedUpdatedWorldHull : Option {WORLDS}.WorldBands := {hull}",
    ])
    facts = (
        ("originalComparisonPair", "comparisonPair {r} {d} = some publishedComparisonPair"),
        ("originalComparisonView", "comparisonView {r} {d} = some publishedComparisonView"),
        ("originalComparisonKinds", f"comparisonKinds {{r}} {{d}} = some {kinds}"),
        ("originalUpdatedWorlds", f"(study {{r}} {{d}}).map (fun s => {WORLDS}.report s publishedCensorRows) = some publishedUpdatedWorlds"),
        ("originalUpdatedWorldHull", f"(study {{r}} {{d}}).map (fun s => {WORLDS}.hull s publishedUpdatedWorlds) = some publishedUpdatedWorldHull"),
        ("originalUpdatedWorldKind", f"(study {{r}} {{d}}).map (fun s => {WORLDS}.kind s publishedCensorRows) = some {kind}"),
    )
    for name, expression in facts:
        src.checked(name, expression.format(r="requestValue", d="originalValues"))
        claims.append((name, expression.format(r="r", d="docs")))

    lines.extend([
        "def comparedWorlds (r : Value) (docs : Materials) : Prop :=",
        "  ∀ s qs, study r docs = some s → censorRegistration r docs = some qs →",
        f"    {WORLDS}.Sound s (posteriorWorld r docs) qs publishedCensorWidths publishedCensorRows ∧",
        "    ∀ pair view, comparisonPair r docs = some pair → comparisonView r docs = some view →",
        f"      {COMPARISON}.Sound s (posteriorWorld r docs) qs publishedCensorWidths publishedCensorRows pair view",
        "theorem comparedWorldsFromOriginals : comparedWorlds requestValue originalValues := by",
        "  intro s qs hs hq",
        "  have geometry : s.geometry = true := by simpa [recovered,hs] using originalGeometry",
        "  have weights : s.registeredWeightsOK = true := by simpa [recovered,hs] using originalWeightsOK",
        "  have lowers : s.worldMassLowersOK = true := by simpa [recovered,hs] using originalMassLowers",
        "  have posterior := censoredPosteriorFromOriginals s qs hs hq",
        f"  cases hm : originalValues.lookup {model} with",
        "  | none => simp [study,hm] at hs", "  | some model =>",
        f"    have parsed : SciCert.UQ.CoupledPosteriorOriginals.reconstruct (n := {len(src.axes)})",
        f"        requestValue model {wrapper} {target} (fun fit name pin => recoverWorld fit originalValues name pin) = some s := by",
        "      simpa [study,hm] using hs",
        f"    refine ⟨{WORLDS}.reconstructed_worlds parsed geometry weights posterior,?_⟩",
        "    intro pair view hp hv",
        f"    have selected : {COMPARISON}.compare s publishedCensorRows pair = some view := by",
        "      simpa [comparisonView,hs,hp] using hv",
        f"    exact {COMPARISON}.reconstructed_comparison parsed geometry weights lowers posterior selected",
    ])
    src.audit("comparedWorldsFromOriginals")
    claims.append(("comparedWorldsFromOriginals", "comparedWorlds r docs"))
    return claims


def receipt(audits):
    base = censored.receipt(audits)
    require(all(f"{flow.NAMESPACE}.{name}" in audits for names in _AUDITS.values() for name in names), flow.BINDING)
    return {**base, **dict.fromkeys(_AUDITS, True)}
