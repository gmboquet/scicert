"""Publish the original-instrument joint forecast under registered chronology mixtures."""
from scicert.core.errors import require
from . import calibrated_posterior_native as polygon, coupled_history_native as flow
from . import coupled_joint_prediction_native as instruments, joint_identification_native as joint


ORIGINALS = "SciCert.UQ.CoupledChronologyJointPredictiveOriginals"
MEASURE = "SciCert.UQ.CoupledChronologyJointPredictiveMeasure"
MODULE = "SciCert.UQ.CoupledChronologyJointPredictivePosterior"
REPORT = "SciCert.UQ.CoupledChronologyPredictivePosterior"
MODULES = (*instruments.MODULES[:-1], ORIGINALS, MEASURE, REPORT, MODULE)
METHODS = ("SciCert.Wire.equalSome", ORIGINALS + ".registration_source", MEASURE + ".component_sound", MEASURE + ".world_sound",
           instruments.MEASURE + ".replay_sound", instruments.WITNESS + ".commonNoiseCoupling",
           REPORT + ".scenario_defined", MODULE + ".reconstructed_prediction")
AUDITS = ("sourceChronologyJointInputs", "sourceChronologyJointRegistration", "sourceChronologyJointCharts",
          "sourceChronologyJointMasses", "sourceChronologyJointReports", "sourceChronologyJointHull",
          "sourceChronologyJointKinds", "originalChronologyJointForecast")


def emit(src, request):
    finding, lines, budget = src.finding, src.lines, src.budget
    require(finding["joint_future_reading_method"] == instruments.METHOD
            and finding["future_reading_marginal_noise_law"] == "centered-triangular-given-history-and-fit/v1"
            and finding["future_reading_conditional_independence_assumed"] is False, flow.BINDING)
    fields, widths = instruments.publish_instruments(
        src, request[instruments.INPUT], field=instruments.INPUT, minimum=2,
        input_name="publishedChronologyJointInput", charts_name="publishedChronologyJointCharts")
    band = lambda value: polygon._band(value, budget)
    optional = lambda value: polygon._optional(value, band)

    def component(row):
        require(type(row) is dict and row.keys() == {"evidence", "event", "complement"}, flow.BINDING)
        return "⟨" + ",".join(band(row[k]) for k in ("evidence", "event", "complement")) + "⟩"

    def forecast(row):
        modes = row["component_joint_future_reading_masses"]
        require(modes.keys() == finding["chronology_prior"]["windows"].keys(), flow.BINDING)
        slots = polygon._quoted_map(modes, lambda item: polygon._optional(item, component))
        event, complement = (band(row[k]) for k in
                             ("joint_future_reading_event_mass", "joint_future_reading_complement_mass"))
        return f"⟨{slots},{event},{complement}⟩"

    rows = polygon._quoted_map(finding["histories"], forecast)
    reports = polygon._quoted_map(finding["posteriors"], lambda r: optional(r["joint_future_reading_probability"]))
    hull = optional(finding["joint_future_reading_probability_over_priors"])
    overall, individual = map(joint._string, (finding["result_kind"], finding["joint_future_reading_result_kind"]))
    model = joint._string(src.model_id)
    lines.extend([
        "def jointField (v : Value) (key : String) : Option Value := do",
        "  let .object fs := v | none", "  fs.lookup key",
        *instruments.instrument_charts("chronologyJointCharts", "futureRegistration", model),
        f"def publishedChronologyJointWidths : List ℚ := {widths}",
        f"def publishedChronologyJointRows : {REPORT}.ForecastRows := {rows}",
        f"def publishedChronologyJointReports : {REPORT}.Reports := {reports}",
        f"def publishedChronologyJointHull : Option (ℚ × ℚ) := {hull}",
        "def chronologyJointMassChecks (r : Value) (docs : Materials) := do",
        "  let q ← declaredPrior r docs", "  let qs ← futureRegistration r docs",
        f"  return {MODULE}.rowChecks q (mixtureWorld r docs) worldMasses qs",
        "    publishedChronologyJointWidths publishedChronologyJointRows",
        "def chronologyJointReports (r : Value) (docs : Materials) := (declaredPrior r docs).map fun q =>",
        f"  {REPORT}.report q worldMasses publishedChronologyJointRows",
        "def chronologyJointKinds (r : Value) (docs : Materials) := do",
        "  let q ← declaredPrior r docs", "  let rs ← chronologyJointReports r docs",
        f"  let fitted := SciCert.UQ.CoupledChronologyMixture.kind (SciCert.UQ.CoupledChronologyMixture.report q worldMasses)",
        f"  return ({REPORT}.kind fitted rs,{instruments.MODULE}.predictionKind rs)",
    ])
    claims = []

    def claim(label, predicate, *, proof=None):
        local = predicate("requestValue", "originalValues")
        if proof is not None:
            lines.append(f"theorem {label} : {local} := {proof}")
            src.audit(label)
        else:
            src.checked(label, local)
        claims.append((label, predicate("r", "docs")))

    claim("sourceChronologyJointInputs", lambda r, _: f'jointField {r} "{instruments.INPUT}" = some publishedChronologyJointInputValue',
          proof="by rfl")
    claim("sourceChronologyJointRegistration", lambda r, docs:
          f"(futureRegistration {r} {docs}).map (fun qs => qs.map (fun q => "
          f"(q.channel,q.lower,q.upper,q.interval,q.source,q.calibration))) = some {fields}")
    claim("sourceChronologyJointCharts", lambda r, docs: f"chronologyJointCharts {r} {docs} = some publishedChronologyJointChartsValue",
          proof="by\n  apply SciCert.Wire.equalSome (SciCert.Wire.sameValue 64)\n  decide +kernel")
    claim("sourceChronologyJointMasses", lambda r, docs: f"chronologyJointMassChecks {r} {docs} = some true")
    claim("sourceChronologyJointReports", lambda r, docs: f"chronologyJointReports {r} {docs} = some publishedChronologyJointReports")
    claim("sourceChronologyJointHull", lambda r, docs:
          f"(chronologyJointReports {r} {docs}).map {REPORT}.hull = some publishedChronologyJointHull")
    claim("sourceChronologyJointKinds", lambda r, docs: f"chronologyJointKinds {r} {docs} = some ({overall},{individual})")
    lines.extend([
        "def physicalChronologyJointForecast (r : Value) (docs : Materials) : Prop :=",
        "  ∀ q qs, declaredPrior r docs = some q → futureRegistration r docs = some qs →",
        f"    {MODULE}.Sound q (mixtureWorld r docs) worldMasses qs publishedChronologyJointWidths publishedChronologyJointRows",
        "theorem originalChronologyJointForecast : physicalChronologyJointForecast requestValue originalValues := by",
        "  intro q qs fitted selected",
        "  have masses : SciCert.UQ.CoupledChronologyMixture.rowsOK q (mixtureWorld requestValue originalValues) worldMasses = true := by",
        "    simpa [mixtureChecks,fitted] using sourceMasses",
        "  have covered : SciCert.UQ.CoupledChronologyPosteriorLaw.canonicalChecks q",
        "      (mixtureWorld requestValue originalValues) worldMasses = true := by",
        "    simpa [originalCalibrationCoverage,fitted] using sourceCoverage",
        f"  have replay : {MODULE}.rowChecks q (mixtureWorld requestValue originalValues) worldMasses qs",
        "      publishedChronologyJointWidths publishedChronologyJointRows = true := by",
        "    simpa [chronologyJointMassChecks,fitted,selected] using sourceChronologyJointMasses",
        f"  exact {MODULE}.reconstructed_prediction q _ (by decide) worldMasses masses covered qs",
        "    publishedChronologyJointWidths publishedChronologyJointRows replay",
    ])
    src.audit("originalChronologyJointForecast")
    claims.append(("originalChronologyJointForecast", "physicalChronologyJointForecast r docs"))
    return claims


def receipt(audits):
    require(all(f"{flow.NAMESPACE}.{label}" in audits for label in AUDITS), flow.BINDING)
    return {
        "original_joint_future_reading_registration_kernel_checked": True,
        "original_joint_future_reading_world_masses_kernel_checked": True,
        "original_chronology_component_joint_forecast_masses_kernel_checked": True,
        "original_frechet_joint_future_probability_kernel_checked": True,
        "original_joint_future_reading_coupling_exists_kernel_checked": True,
    }
