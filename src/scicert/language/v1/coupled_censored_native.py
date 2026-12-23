"""Certify physical posterior updates from original interval-censored readings."""
from scicert.core.errors import require
from scicert.evidence import coupled_history
from . import calibrated_posterior_native as polygon, coupled_history_native as flow
from . import coupled_joint_prediction_native as forecasts, joint_identification_native as joint

MODULE = "SciCert.UQ.CoupledCensoredPosterior"
EVENT = "SciCert.UQ.CoupledCensoredEvent"
CELL = "SciCert.UQ.CalibratedCensoredPosterior"
REPORTS = "SciCert.UQ.CoupledCensoredReports"
POSTERIOR_LAW = "SciCert.UQ.CoupledCensoredPosteriorLaw"
INPUT = "censored_readings"
RESULT = coupled_history.CENSORED_RESULT
SOURCE_IMPORTS = (EVENT, POSTERIOR_LAW)
MODULES = SOURCE_IMPORTS
METHODS = (forecasts.INSTRUMENTS + ".marginal_bounds", forecasts.LAW + ".rectangle_bounds",
           forecasts.WITNESS + ".commonNoiseCoupling", CELL + ".cell_sound", CELL + ".replay_sound",
           CELL + ".replay_registered", CELL + ".evidence_dominated",
           "SciCert.UQ.CalibratedPolygonPosterior.Sensor.ofCalibration_width",
           "SciCert.UQ.CalibratedPolygonPosterior.integrate_fitted_point",
           "SciCert.UQ.CalibratedPredictiveMeasure.replay_fitted_points",
           MODULE + ".registration_observations", MODULE + ".coupling_exists", REPORTS + ".named_bounds",
           MODULE + ".reconstructed_posterior", EVENT + ".observedHistory_eq", EVENT + ".reconstructed_events",
           POSTERIOR_LAW + ".reconstructed_law")

_AUDITS = {
    "original_censored_reading_registration_kernel_checked": ("censoredInput", "censoredInstruments", "censoredCharts"),
    "original_censored_reading_membership_kernel_checked": ("originalCensoredMembership",),
    "original_coarsened_target_masses_kernel_checked": ("originalCensoredMasses",),
    "original_coarsened_normalizers_kernel_checked": ("originalCensoredReports", "originalCensoredKind"),
    "coarsened_target_posterior_kernel_checked": ("originalCensoredHull", "censoredPosteriorFromOriginals"),
    "original_censored_event_measure_kernel_checked": ("observedMeasureFromOriginals",),
    "normalized_coarsened_posterior_measure_kernel_checked": ("namedCensoredLawFromOriginals",),
}


def emit(src, request):
    adopted = request[INPUT]
    finding, lines, budget = src.finding, src.lines, src.budget
    require(finding["coarsened_update_method"] == "shared-calibration-cell-interval-censoring/v1"
            and finding["coarsened_reading_evidence"] == "inclusive-original-reading-interval-membership/v1"
            and finding["coarsened_reading_marginal_noise_law"] == "centered-triangular-given-history-and-fit/v1"
            and finding["withheld_observations_used_in_initial_fit"] is False
            and finding["withheld_observations_used_in_likelihood"] is True
            and finding["coarsening_threshold_preregistration_established"] is False, flow.BINDING)
    fields, widths = forecasts.publish_instruments(
        src, adopted, field="censored_readings", minimum=1, input_name="publishedCensoredInput",
        charts_name="publishedCensoredCharts", extra_fields=("observation_form",))
    forms = [row["observation_form"] for row in finding["censored_readings"]["readings"]]
    require(all(form in ("coarsened-point", "reported-interval") for form in forms), flow.BINDING)

    def band(value):
        return polygon._band(value, budget)

    def masses(history):
        row = history["coarsened_masses"]
        return "(" + ",".join(band(row[k]) for k in ("evidence", "event", "complement")) + ")"

    def view(prior):
        row = prior["coarsened_posterior"]
        return "⟨" + ",".join((band(row["evidence"]), joint._string(row["status"]),
                               polygon._optional(row["target_probability"], band))) + "⟩"

    rows = polygon._quoted_map(finding["histories"], masses)
    reports = polygon._quoted_map(finding["posteriors"], view)
    hull = polygon._optional(finding["coarsened_target_probability_over_priors"], band)
    kind = joint._string(finding["coarsened_result_kind"])
    wrapper, model, target = map(joint._string, (src.wrapper, src.model_id, finding["target_id"]))
    lines.extend([
        "def jointField (v : Value) (key : String) : Option Value := do",
        "  let .object fs := v | none", "  fs.lookup key",
        "def censorRegistration (r : Value) (docs : Materials) := do",
        f"  let wrapper ← docs.lookup {wrapper}", f"  let model ← docs.lookup {model}",
        f"  {MODULE}.registration r wrapper model (fun pin => docs.lookup pin)",
        *forecasts.instrument_charts("censorCharts", "censorRegistration", model),
        "def censorForms (r : Value) (docs : Materials) : Option (List String) := do",
        "  let qs ← censorRegistration r docs",
        "  qs.mapM fun q => do",
        "    let reading ← docs.lookup q.source",
        f"    {MODULE}.observationForm q reading",
        f"def publishedCensorForms : List String := {flow.strings(forms)}",
        f"def publishedCensorWidths : List ℚ := {widths}",
        f"def publishedCensorRows : {MODULE}.Rows := {rows}",
        f"def publishedCensorReports : {MODULE}.Reports := {reports}",
        f"def publishedCensorHull : Option Band := {hull}",
        "def censorMassChecks (r : Value) (docs : Materials) := do",
        "  let s ← study r docs", "  let qs ← censorRegistration r docs",
        f"  return {MODULE}.rowsOK s (posteriorWorld r docs) qs publishedCensorWidths publishedCensorRows",
        "def censorReports (r : Value) (docs : Materials) := do",
        "  let s ← study r docs", f"  {MODULE}.report s publishedCensorRows",
    ])
    claims = []

    def claim(name, expression, *, wire=False):
        statement = expression("requestValue", "originalValues")
        if wire:
            lines.append(f"theorem {name} : {statement} := by rfl")
            src.audit(name)
        else:
            src.checked(name, statement)
        claims.append((name, expression("r", "docs")))

    claim("censoredInput", lambda r, d: f'jointField {r} "censored_readings" = some publishedCensoredInputValue',
          wire=True)
    claim("censoredInstruments", lambda r, d: f"(censorRegistration {r} {d}).map (fun qs => qs.map (fun q => "
          f"(q.channel,q.lower,q.upper,q.interval,q.source,q.calibration))) = some {fields}")
    claim("censoredCharts", lambda r, d: f"censorCharts {r} {d} = some publishedCensoredChartsValue", wire=True)
    claim("originalCensoredMembership", lambda r, d: f"censorForms {r} {d} = some publishedCensorForms")
    claim("originalCensoredMasses", lambda r, d: f"censorMassChecks {r} {d} = some true")
    claim("originalCensoredReports", lambda r, d: f"censorReports {r} {d} = some publishedCensorReports")
    claim("originalCensoredHull", lambda r, d: f"(censorReports {r} {d}).map {MODULE}.hull = some publishedCensorHull")
    claim("originalCensoredKind", lambda r, d: f"(censorReports {r} {d}).map {MODULE}.kind = some {kind}")

    lines.extend([
        "def censoredCertificate (r : Value) (docs : Materials) : Prop :=",
        "  ∀ s qs, study r docs = some s → censorRegistration r docs = some qs →",
        f"    {MODULE}.Sound s (posteriorWorld r docs) qs publishedCensorWidths publishedCensorRows",
        "def observedMeasure (r : Value) (docs : Materials) : Prop :=",
        "  ∀ s qs, study r docs = some s → censorRegistration r docs = some qs →",
        f"    {EVENT}.EventMeasures s (posteriorWorld r docs) qs publishedCensorWidths",
        "def namedCensoredLaw (r : Value) (docs : Materials) : Prop :=",
        "  ∀ s qs, study r docs = some s → censorRegistration r docs = some qs →",
        f"    {POSTERIOR_LAW}.LawSound s (posteriorWorld r docs) qs publishedCensorWidths publishedCensorRows",
        "private theorem originalCensoredInference :",
        "    ∀ s qs, study requestValue originalValues = some s → censorRegistration requestValue originalValues = some qs →",
        f"      {MODULE}.Sound s (posteriorWorld requestValue originalValues) qs publishedCensorWidths publishedCensorRows ∧",
        f"      {EVENT}.EventMeasures s (posteriorWorld requestValue originalValues) qs publishedCensorWidths ∧",
        f"      {POSTERIOR_LAW}.LawSound s (posteriorWorld requestValue originalValues) qs publishedCensorWidths publishedCensorRows := by",
        "  intro s qs hs hq",
        "  have geometry : s.geometry = true := by simpa [recovered,hs] using originalGeometry",
        "  have weights : s.registeredWeightsOK = true := by simpa [recovered,hs] using originalWeightsOK",
        f"  have checked : {MODULE}.rowsOK s (posteriorWorld requestValue originalValues) qs publishedCensorWidths publishedCensorRows = true := by",
        "    simpa [censorMassChecks,hs,hq] using originalCensoredMasses",
        f"  cases hm : originalValues.lookup {model} with",
        "  | none => simp [study,hm] at hs", "  | some model =>",
        f"    have parsed : SciCert.UQ.CoupledPosteriorOriginals.reconstruct (n := {len(src.axes)})",
        f"        requestValue model {wrapper} {target} (fun fit name pin => recoverWorld fit originalValues name pin) = some s := by",
        "      simpa [study,hm] using hs",
        f"    have posterior := {MODULE}.reconstructed_posterior parsed geometry weights checked",
        f"    exact ⟨posterior,{EVENT}.reconstructed_events parsed geometry posterior,",
        f"      {POSTERIOR_LAW}.reconstructed_law parsed geometry weights posterior⟩",
        "theorem censoredPosteriorFromOriginals : censoredCertificate requestValue originalValues :=",
        "  fun s qs hs hq => (originalCensoredInference s qs hs hq).1",
        "theorem observedMeasureFromOriginals : observedMeasure requestValue originalValues :=",
        "  fun s qs hs hq => (originalCensoredInference s qs hs hq).2.1",
        "theorem namedCensoredLawFromOriginals : namedCensoredLaw requestValue originalValues :=",
        "  fun s qs hs hq => (originalCensoredInference s qs hs hq).2.2",
    ])
    for name, conclusion in (("censoredPosteriorFromOriginals", "censoredCertificate"),
                             ("observedMeasureFromOriginals", "observedMeasure"),
                             ("namedCensoredLawFromOriginals", "namedCensoredLaw")):
        src.audit(name)
        claims.append((name, conclusion + " r docs"))
    return claims


def receipt(audits):
    required = {"originalCoupledPosterior", *(name for names in _AUDITS.values() for name in names)}
    require(all(f"{flow.NAMESPACE}.{name}" in audits for name in required), flow.BINDING)
    return dict.fromkeys(_AUDITS, True)
