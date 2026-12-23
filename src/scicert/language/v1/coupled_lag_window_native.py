"""Reconstruct posterior target and chronology probabilities on the same original histories."""
from scicert.core.errors import require
from . import calibrated_posterior_native as polygon, coupled_history_native as flow
from . import joint_identification_native as joint


ORIGINALS = "SciCert.UQ.CoupledPosteriorOriginals"
MEASURE = "SciCert.UQ.CoupledLagWindowMeasure"
TAILS = "SciCert.UQ.CoupledLagWindowTails"
MODULE = "SciCert.UQ.CoupledLagWindowPosterior"
MODULES = (MEASURE, TAILS, MODULE)
METHODS = ("SciCert.UQ.CoupledPosteriorMeasure.physical_likelihood_integrable", MEASURE + ".original_world_masses",
           MEASURE + ".named_world_partition", MEASURE + ".named_world_mass_order", MEASURE + ".full_evidence",
           MEASURE + ".full_event_masses", MEASURE + ".named_world_outside_partition",
           MEASURE + ".regional_masses", TAILS + ".named_world_masses",
           MODULE + ".reconstructed_lag_window")


def emit(src):
    finding, lines, budget = src.finding, src.lines, src.budget
    registration = finding["lag_window"]
    first, second = registration["first"], registration["second"]
    require(set(registration) == {"first", "second", "lower_seconds", "upper_seconds"}
            and first in src.channels and second in src.channels and first != second, flow.BINDING)

    def band(value):
        return polygon._band(value, budget)

    def optional(value):
        return polygon._optional(value, band)

    def masses(data):
        require(set(data) == {"evidence", "event", "complement"}, flow.BINDING)
        return "⟨" + ",".join(band(data[key]) for key in ("evidence", "event", "complement")) + "⟩"

    def mass_row(world):
        inside = masses(world["lag_window_masses"])
        outside = masses(world["outside_lag_window_masses"])
        return f"⟨{inside},{outside}⟩"

    def report(data):
        fields = ("target_event_probability", "lag_window_probability", "joint_target_event_probability")
        require(set(data) == {"status", "evidence", *fields}, flow.BINDING)
        terms = [joint._string(data["status"]), band(data["evidence"]), *(optional(data[k]) for k in fields)]
        return "⟨" + ",".join(terms) + "⟩"

    def outside_report(scenario):
        view = report(scenario["outside_lag_window"])
        contrast = optional(scenario["lag_window_target_probability_contrast"])
        return f"⟨{view},{contrast}⟩"

    span = band([registration["lower_seconds"], registration["upper_seconds"]])
    rows = polygon._quoted_map(finding["histories"], mass_row)
    reports = polygon._quoted_map(finding["posteriors"], lambda scenario: report(scenario["given_lag_window"]))
    outside_reports = polygon._quoted_map(finding["posteriors"], outside_report)
    lines.extend([
        f"def publishedLagWindow : {ORIGINALS}.LagWindowRegistration := "
        f"⟨{joint._string(first)},{joint._string(second)},{span}⟩",
        f"def lagMasses : {MODULE}.Rows := {rows}",
        f"def lagReports : {MODULE}.Reports := {reports}",
        f"def outsideLagReports : {MODULE}.OutsideReports := {outside_reports}",
        "def lagChecks (r : Value) (docs : Materials) : Option Bool := do",
        "  let s ← study r docs", f"  let q ← {ORIGINALS}.lagWindow? r",
        f"  return {MODULE}.rowsOK s (posteriorWorld r docs) q lagMasses",
        "def lagConditionals (r : Value) (docs : Materials) :=",
        f"  (study r docs).map fun s => {MODULE}.report s lagMasses",
        "def outsideLagConditionals (r : Value) (docs : Materials) :=",
        f"  (study r docs).map fun s => {MODULE}.outsideReport s lagMasses",
    ])
    # Bind the registry, mass certificate and published probabilities to the
    # specific decoded request and documents in Source.finish's byte theorem.
    claims = []

    def claim(label, expression):
        src.checked(label, expression("requestValue", "originalValues"))
        claims.append((label, expression("r", "docs")))

    claim("originalLagWindow", lambda r, docs: f"{ORIGINALS}.lagWindow? {r} = some publishedLagWindow")
    claim("originalLagMasses", lambda r, docs: f"lagChecks {r} {docs} = some true")
    claim("originalLagReports", lambda r, docs: f"lagConditionals {r} {docs} = some lagReports")
    claim("originalOutsideLagReports", lambda r, docs: f"outsideLagConditionals {r} {docs} = some outsideLagReports")
    for function, hulls in (
        ("lagConditionals", (
            ("conditionalLagHull", "hull", "target_event_probability_given_lag_window_over_priors"),
            ("lagSelectionHull", "lagHull", "lag_window_probability_over_priors"),
            ("jointTargetLagHull", "jointHull", "joint_target_event_and_lag_window_probability_over_priors"),
        )),
        ("outsideLagConditionals", (
            ("conditionalOutsideLagHull", "outsideHull", "target_event_probability_outside_lag_window_over_priors"),
            ("outsideLagSelectionHull", "outsideLagHull", "outside_lag_window_probability_over_priors"),
            ("jointTargetOutsideLagHull", "outsideJointHull", "joint_target_event_and_outside_lag_window_probability_over_priors"),
            ("lagTargetContrastHull", "contrastHull", "lag_window_target_probability_contrast_over_priors"),
        )),
    ):
        for label, method, key in hulls:
            expected = optional(finding[key])
            claim(label, lambda r, docs: f"({function} {r} {docs}).map {MODULE}.{method} = some ({expected})")

    model, wrapper, target = map(joint._string, (src.model_id, src.wrapper, finding["target_id"]))
    lines.extend([
        "def lagPosteriorSound (r : Value) (docs : Materials) : Prop :=",
        f"  ∀ s q, study r docs = some s → {ORIGINALS}.lagWindow? r = some q →",
        f"    {MODULE}.Sound s (posteriorWorld r docs) q lagMasses",
        "theorem originalLagPosterior : lagPosteriorSound requestValue originalValues := by",
        "  intro s q hs hq",
        "  have weights : s.registeredWeightsOK = true := by",
        "    change recovered = some s at hs", "    simpa [hs] using originalWeightsOK",
        f"  have ok : {MODULE}.rowsOK s (posteriorWorld requestValue originalValues) q lagMasses = true := by",
        "    simpa [lagChecks,hs,hq] using originalLagMasses",
        f"  cases hm : originalValues.lookup {model} with",
        "  | none => simp [study,hm] at hs",
        "  | some model =>",
        f"    have parsed : {ORIGINALS}.reconstruct (n := {len(src.axes)}) requestValue model {wrapper} {target}",
        "        (fun fit name pin => recoverWorld fit originalValues name pin) = some s := by",
        "      simpa [study,hm] using hs",
        f"    exact {MODULE}.reconstructed_lag_window parsed weights ok",
    ])
    src.audit("originalLagPosterior")
    return [*claims, ("originalLagPosterior", "lagPosteriorSound r docs")]
