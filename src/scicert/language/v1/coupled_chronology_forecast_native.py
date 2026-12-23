"""Original-input posterior predictive probabilities under a mixture of chronology windows."""
from scicert.core.errors import require
from . import calibrated_posterior_native as polygon, coupled_chronology_native as hierarchy
from . import coupled_predictive_native as predictive, joint_identification_native as joint


ORIGINALS = "SciCert.UQ.CoupledChronologyPredictiveOriginals"
MEASURE = "SciCert.UQ.CoupledChronologyPredictiveMeasure"
MODULE = "SciCert.UQ.CoupledChronologyPredictivePosterior"
MODULES = (ORIGINALS, "SciCert.UQ.CoupledChronologyComponentMeasure", MEASURE, MODULE)
METHODS = (ORIGINALS + ".registration_source", MEASURE + ".component_sound", MEASURE + ".world_sound",
           MODULE + ".scenario_defined", MODULE + ".kind_exact", MODULE + ".reconstructed_prediction")
MODE_METHODS = (MEASURE + ".component_fitted_mass", MODULE + ".reconstructed_mode_prediction")
MODE_CLAIM = "original_chronology_mode_forecasts_kernel_checked"
MODE_AUDITS = ("sourceModeForecastReports", "sourceModeForecastHulls", "sourceModeForecastKind", "originalModeForecastSound")


def emit(src, registered, *, modes=False):
    expected = predictive.publish_registration(src, registered)
    finding = src.finding
    windows = finding["chronology_prior"]["windows"]

    def band(value):
        return polygon._band(value, src.budget)

    def component(value):
        require(type(value) is dict and set(value) == {"evidence", "event", "complement"}, hierarchy.BINDING)
        return "⟨" + ",".join(band(value[k]) for k in ("evidence", "event", "complement")) + "⟩"

    def world(value):
        entries = value["component_future_reading_masses"]
        require(type(entries) is dict and entries.keys() == windows.keys(), hierarchy.BINDING)
        detail = polygon._quoted_map(entries, lambda v: polygon._optional(v, component))
        return "⟨" + ",".join((detail, band(value["future_reading_event_mass"]),
                               band(value["future_reading_complement_mass"]))) + "⟩"

    reports = polygon._quoted_map(finding["posteriors"], lambda v: polygon._optional(v["future_reading_probability"], band))
    src.lines.extend([
        f"def forecastMasses : {MODULE}.ForecastRows := {polygon._quoted_map(finding['histories'], world)}",
        f"def publishedForecasts : List (String × Option (ℚ × ℚ)) := {reports}",
        "def publishedForecastHull : Option (ℚ × ℚ) := " + polygon._optional(finding["future_reading_probability_over_priors"], band),
        "def forecastChecks (r : Value) (docs : Materials) : Option Bool := do",
        "  let (q,f) ← forecastRegistration r docs",
        f"  return {MODULE}.predictionsOK q (mixtureWorld r docs) worldMasses f publishedFutureWidth forecastMasses",
        "def forecastReports (r : Value) (docs : Materials) :=",
        f"  (declaredPrior r docs).map fun q => {MODULE}.report q worldMasses forecastMasses",
        "def forecastKind (r : Value) (docs : Materials) := do",
        f"  let fitted ← (mixtureReports r docs).map {hierarchy.MODULE}.kind",
        f"  return {MODULE}.kind fitted (← forecastReports r docs)",
    ])
    claims = []

    def claim(name, expression, *, structural=False):
        closed = expression("requestValue", "originalValues")
        if structural:
            src.lines.append(f"theorem {name} : {closed} := by rfl")
            src.audit(name)
        else:
            src.checked(name, closed)
        claims.append((name, expression("r", "docs")))

    predictive.registration_claims(claim, expected)
    claim("originalForecastMasses", lambda r, d: f"forecastChecks {r} {d} = some true")
    claim("originalForecastReports", lambda r, d: f"forecastReports {r} {d} = some publishedForecasts")
    claim("originalForecastHull", lambda r, d: f"(forecastReports {r} {d}).map {MODULE}.hull = some publishedForecastHull")
    claim("originalForecastKind", lambda r, d: f"forecastKind {r} {d} = some {joint._string(finding['result_kind'])}")
    src.lines.extend([
        "def forecastSound (r : Value) (docs : Materials) : Prop :=",
        "  ∀ q f, forecastRegistration r docs = some (q,f) →",
        f"    {MODULE}.Sound q (mixtureWorld r docs) worldMasses f publishedFutureWidth forecastMasses",
        "theorem originalForecastSound : forecastSound requestValue originalValues := by",
        "  intro q f registered",
        "  have prior : declaredPrior requestValue originalValues = some q := by simp [declaredPrior,registered]",
        f"  have checked : {hierarchy.MODULE}.rowsOK q (mixtureWorld requestValue originalValues) worldMasses = true := by",
        "    simpa [mixtureChecks,prior] using sourceMasses",
        f"  have canonical : {hierarchy.POSTERIOR_LAW}.canonicalChecks q (mixtureWorld requestValue originalValues) worldMasses = true := by",
        "    simpa [originalCalibrationCoverage,prior] using sourceCoverage",
        f"  have forecast : {MODULE}.predictionsOK q (mixtureWorld requestValue originalValues) worldMasses f",
        "      publishedFutureWidth forecastMasses = true := by simpa [forecastChecks,registered] using originalForecastMasses",
        f"  exact {MODULE}.reconstructed_prediction q _ (by decide) worldMasses checked canonical f",
        "    publishedFutureWidth forecastMasses forecast",
    ])
    src.audit("originalForecastSound")
    claims.append(("originalForecastSound", "forecastSound r docs"))
    if modes:
        _emit_modes(src, claim)
        claims.append(("originalModeForecastSound", "modeForecastSound r docs"))
    return claims


def _emit_modes(src, claim):
    finding = src.finding
    bounds, scenarios = finding["chronology_mode_forecasts"], finding["posteriors"]
    require(bounds.keys() == finding["chronology_prior"]["windows"].keys()
            and all(row["chronology_mode_forecasts"].keys() == bounds.keys() for row in scenarios.values()),
            hierarchy.BINDING)

    def optional(value):
        return polygon._optional(value, lambda band: polygon._band(band, src.budget))

    def report(label):
        return polygon._quoted_map(scenarios, lambda row: optional(row["chronology_mode_forecasts"][label]))

    published = joint._list(f"({joint._string(label)},{report(label)})" for label in sorted(bounds))
    reports, hulls, kind, sound = MODE_AUDITS
    src.lines.extend([
        f"def publishedModeForecasts : List (String × {MODULE}.Reports) := {published}",
        "def publishedModeForecastHulls : List (String × Option (ℚ × ℚ)) := " + polygon._quoted_map(bounds, optional),
        "def modeForecastReports (r : Value) (docs : Materials) := (declaredPrior r docs).map fun q =>",
        f"  q.windows.map fun (k,_) => (k,{MODULE}.modeReport q worldMasses forecastMasses k)",
        "def modeForecastHulls (r : Value) (docs : Materials) :=",
        f"  (modeForecastReports r docs).map (List.map fun (k,rs) => (k,{MODULE}.hull rs))",
    ])
    claim(reports, lambda r, d: f"modeForecastReports {r} {d} = some publishedModeForecasts")
    claim(hulls, lambda r, d: f"modeForecastHulls {r} {d} = some publishedModeForecastHulls")
    classification = joint._string(finding["chronology_mode_forecast_result_kind"])
    claim(kind, lambda r, d: f"(declaredPrior {r} {d}).map (fun q => "
          f"{MODULE}.modeKind q worldMasses forecastMasses) = some {classification}")
    src.lines.extend([
        "def modeForecastSound (r : Value) (docs : Materials) : Prop :=",
        "  ∀ q f, forecastRegistration r docs = some (q,f) →",
        f"    {MODULE}.ModesSound q (mixtureWorld r docs) worldMasses f publishedFutureWidth forecastMasses",
        f"theorem {sound} : modeForecastSound requestValue originalValues := by",
        "  intro q f registered",
        "  have prior : declaredPrior requestValue originalValues = some q := by simp [declaredPrior,registered]",
        f"  have checked : {hierarchy.MODULE}.rowsOK q (mixtureWorld requestValue originalValues) worldMasses = true := by",
        "    simpa [mixtureChecks,prior] using sourceMasses",
        f"  exact {MODULE}.reconstructed_mode_prediction q _ worldMasses checked f publishedFutureWidth forecastMasses",
        "    (originalForecastSound q f registered)",
    ])
    src.audit(sound)
