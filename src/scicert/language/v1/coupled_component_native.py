"""Bind posterior probabilities of a named chronology component to the adopted request."""
from scicert.core.errors import require
from . import calibrated_posterior_native as polygon, coupled_chronology_native as hierarchy
from . import joint_identification_native as joint


ORIGINALS = "SciCert.UQ.CoupledChronologyComponentOriginals"
MEASURE = "SciCert.UQ.CoupledChronologyComponentMeasure"
MARGINAL = "SciCert.UQ.CoupledChronologyComponentMarginal"
MODULE = "SciCert.UQ.CoupledChronologyComponentPosterior"
MODULES = (ORIGINALS, MEASURE, MARGINAL, MODULE)
METHODS = (ORIGINALS + ".registration_source", MEASURE + ".slot_prior", MEASURE + ".selected_bounds",
           MEASURE + ".selected_partition", MEASURE + ".full_partition", MEASURE + ".labelled_posterior",
           MARGINAL + ".marginal_law", MODULE + ".kind_exact", MODULE + ".mass_report", MODULE + ".reconstructed_component")
HULLS = (("selectedProbabilityHull", "componentHull", "chronology_component_probability_over_priors"),
         ("selectedAndTargetHull", "jointHull", "joint_target_event_and_component_probability_over_priors"),
         ("targetGivenSelectedHull", "conditionalHull", "target_event_probability_given_chronology_component_over_priors"))
ROSTER_CLAIMS = ("original_chronology_mode_roster_kernel_checked",
                 "all_labelled_chronology_posteriors_share_the_fitted_law_kernel_checked")


def _view(row, budget):
    masses = ("evidence", "event_mass", "complement_mass", "other_component_evidence")
    probabilities = ("probability", "joint_target_event_probability", "conditional_target_event_probability")
    require(set(row) == {*masses, *probabilities, "conditional_status"}, hierarchy.BINDING)
    band = lambda value: polygon._band(value, budget)
    optional = lambda key: polygon._optional(row[key], band)
    values = [*(band(row[key]) for key in masses), optional(probabilities[0]), optional(probabilities[1]),
              joint._string(row["conditional_status"]), optional(probabilities[2])]
    return "⟨" + ",".join(values) + "⟩"


def emit(src):
    finding = src.finding
    label = finding["chronology_component"]
    require(type(label) is str and label in finding["chronology_prior"]["windows"], hierarchy.BINDING)

    def band(value):
        return polygon._band(value, src.budget)

    def optional(value):
        return polygon._optional(value, band)

    reports = polygon._quoted_map(finding["posteriors"], lambda row: _view(row["selected_chronology_component"], src.budget))
    src.lines.extend([
        f"def selectedComponent : String := {joint._string(label)}",
        f"def publishedComponentReports : {MODULE}.Reports := {reports}",
        "def componentReports (r : Value) (docs : Materials) := (componentRegistration r docs).map fun (q,k) =>",
        f"  {MODULE}.report q worldMasses k",
        "def hierarchyResultKind (r : Value) (docs : Materials) := do",
        f"  let fitted ← (mixtureReports r docs).map {hierarchy.MODULE}.kind",
        f"  let selected ← (componentReports r docs).map {MODULE}.kind",
        f"  return {MODULE}.overallKind fitted selected",
    ])
    claims = []

    def claim(name, expression):
        src.checked(name, expression("requestValue", "originalValues"))
        claims.append((name, expression("r", "docs")))

    claim("sourceSelectedComponent", lambda r, d: f"componentRegistration {r} {d} = some (publishedPrior,selectedComponent)")
    claim("sourceComponentReports", lambda r, d: f"componentReports {r} {d} = some publishedComponentReports")
    claim("sourceComponentLowerBounds", lambda _r, _d: f"{MEASURE}.lowerChecks worldMasses = true")
    for name, method, key in HULLS:
        expected = optional(finding[key])
        claim(name, lambda r, d: f"(componentReports {r} {d}).map {MODULE}.{method} = some ({expected})")
    claim("sourceComponentKind", lambda r, d: f"(componentReports {r} {d}).map {MODULE}.kind = "
          f"some {joint._string(finding['component_result_kind'])}")
    claim("sourceHierarchyKind", lambda r, d: f"hierarchyResultKind {r} {d} = some {joint._string(finding['result_kind'])}")

    src.lines.extend([
        "def componentSound (r : Value) (docs : Materials) : Prop :=",
        "  ∀ q k, componentRegistration r docs = some (q,k) →",
        f"    {MODULE}.Sound q (mixtureWorld r docs) worldMasses k ∧",
        f"    ∀ (f : {hierarchy.POSTERIOR_LAW}.Family q (mixtureWorld r docs) worldMasses) "
        f"name p, (name,p) ∈ q.priors → {MARGINAL}.MarginalLaw f p",
        "theorem originalComponentSound : componentSound requestValue originalValues := by",
        "  intro q k registered",
        "  have declared : declaredPrior requestValue originalValues = some q := by",
        "    simp [declaredPrior,registered]",
        f"  have checked : {hierarchy.MODULE}.rowsOK q (mixtureWorld requestValue originalValues) worldMasses = true := by",
        "    simpa [mixtureChecks,declared] using sourceMasses",
        f"  exact ⟨{MODULE}.reconstructed_component q _ (by decide) worldMasses checked sourceComponentLowerBounds k,",
        f"    fun f _ p _ => {MARGINAL}.marginal_law f p⟩",
    ])
    src.audit("originalComponentSound")
    return [*claims, ("originalComponentSound", "componentSound r docs")]


def emit_roster(src):
    finding, budget = src.finding, src.budget
    modes, posteriors = finding["chronology_modes"], finding["posteriors"]
    windows = finding["chronology_prior"]["windows"]
    require(modes.keys() == windows.keys() and all(row["chronology_modes"].keys() == modes.keys()
            for row in posteriors.values()), hierarchy.BINDING)
    band = lambda value: polygon._band(value, budget)
    reports, projections = [], []
    for label, mode in sorted(modes.items()):
        budget.tick()
        name = joint._string(label)
        require(mode["window"] == windows[label], hierarchy.BINDING)
        values = polygon._quoted_map(posteriors, lambda row: _view(row["chronology_modes"][label], budget))
        reports.append(f"({name},{values})")
        bounds = [polygon._optional(mode[key], band) for key in (
            "probability", "joint_target_event_probability", "conditional_target_event_probability")]
        projections.append("⟨" + ",".join([name, band(mode["window"]), joint._string(mode["result_kind"]), *bounds]) + "⟩")
    src.lines.extend([
        f"def publishedModeReports : List (String × {MODULE}.Reports) := {joint._list(reports)}",
        "abbrev ModeBand := ℚ × ℚ",
        "def publishedModeProjections : List (String × ModeBand × String × Option ModeBand × Option ModeBand × Option ModeBand) :=",
        f"  {joint._list(projections)}",
        f"def modeReports (q : {hierarchy.REGISTRATION}.Registration) :=",
        f"  q.windows.map fun (k,_) => (k,{MODULE}.report q worldMasses k)",
        f"def modeRosterKind (q : {hierarchy.REGISTRATION}.Registration) := {MODULE}.kind ((modeReports q).flatMap Prod.snd)",
        f"def modeProjections (q : {hierarchy.REGISTRATION}.Registration) :=",
        "  q.windows.map fun (k,window) =>",
        f"    let rows := {MODULE}.report q worldMasses k",
        f"    (k,window,{MODULE}.kind rows,{MODULE}.componentHull rows,{MODULE}.jointHull rows,{MODULE}.conditionalHull rows)",
        "def chronologyModeSound (r : Value) (docs : Materials) : Prop :=",
        "  ∀ q, declaredPrior r docs = some q →",
        f"    (∀ k ∈ q.windows.map Prod.fst, {MODULE}.Sound q (mixtureWorld r docs) worldMasses k) ∧",
        f"    ∀ (f : {hierarchy.POSTERIOR_LAW}.Family q (mixtureWorld r docs) worldMasses)",
        f"      name p, (name,p) ∈ q.priors → {MARGINAL}.MarginalLaw f p",
    ])
    claims = []
    for name, prop in (
            ("originalModeReports", "(declaredPrior r docs).map modeReports = some publishedModeReports"),
            ("originalModeProjections", "(declaredPrior r docs).map modeProjections = some publishedModeProjections"),
            ("originalModeKind", "(declaredPrior r docs).map modeRosterKind = some "
             + joint._string(finding["chronology_modes_result_kind"])),
            ("originalModeLowerMasses", f"{MEASURE}.lowerChecks worldMasses = true")):
        src.checked(name, prop.replace("r docs", "requestValue originalValues"))
        claims.append((name, prop))
    src.lines.extend([
        "theorem originalChronologyModeSound : chronologyModeSound requestValue originalValues := by",
        "  intro q registered",
        f"  have valid : {hierarchy.MODULE}.rowsOK q (mixtureWorld requestValue originalValues) worldMasses = true := by",
        "    simpa [mixtureChecks,registered] using sourceMasses",
        f"  exact ⟨fun k _ => {MODULE}.reconstructed_component q _ (by decide) worldMasses valid originalModeLowerMasses k,",
        f"    fun f _ p _ => {MARGINAL}.marginal_law f p⟩",
    ])
    src.audit("originalChronologyModeSound")
    claims.append(("originalChronologyModeSound", "chronologyModeSound r docs"))
    return claims


def roster_claims(audits):
    required = ("originalModeReports", "originalModeProjections", "originalModeKind", "originalModeLowerMasses",
                "originalChronologyModeSound")
    require(all(f"{hierarchy.flow.NAMESPACE}.{name}" in audits for name in required), hierarchy.BINDING)
    return dict.fromkeys(ROSTER_CLAIMS, True)
