"""Original instruments and joint forecast bounds for withheld readings on one fitted history."""
import json

from scicert.core import wire_document_native
from scicert.core.errors import require
from scicert.evidence import coupled_history
from . import calibrated_posterior_native as polygon, coupled_history_native as flow
from . import coupled_predictive_native as predictive, joint_identification_native as joint


LAW = "SciCert.UQ.CoupledJointPredictionLaw"
MEASURE = "SciCert.UQ.CalibratedJointPredictionMeasure"
MODULE = "SciCert.UQ.CoupledJointPrediction"
EVENT = "SciCert.UQ.CoupledJointPredictionEvent"
CANONICAL = "SciCert.UQ.CoupledPosteriorCanonical"
SHARED = "SciCert.UQ.SharedTriangularReadingLaw"
WITNESS = "SciCert.UQ.CoupledJointPredictionWitness"
INSTRUMENTS = "SciCert.UQ.CalibratedForecastInstruments"
MODULES = (SHARED, INSTRUMENTS, CANONICAL, LAW, WITNESS, MEASURE, MODULE, EVENT)
METHODS = (INSTRUMENTS + ".marginal_bounds", LAW + ".rectangle_bounds", MEASURE + ".cell_sound", MEASURE + ".replay_sound",
           *(SHARED + "." + name for name in ("scaled_noise", "reading_probability", "readings_measurable")),
           WITNESS + ".commonNoiseCoupling", CANONICAL + ".exists_canonical",
           predictive.MODULE + ".named_bounds", MODULE + ".coupling_exists", MODULE + ".reconstructed_prediction",
           EVENT + ".event_measure", EVENT + ".total_measure", EVENT + ".reconstructed_events")
DEPENDENCE = "unrestricted-given-history-and-fit/v1"
METHOD = "shared-calibration-cell-frechet-bounds/v1"
INPUT = "joint_future_readings"
RESULT = coupled_history.JOINT_FORECAST_RESULT
SOURCE_IMPORTS = (EVENT,)
EXPECTED = ("originalJointFutureInputs", "originalJointFutureRegistration", "originalJointFutureInstrumentCharts",
            "originalJointFutureMasses", "originalJointFutureReports", "originalJointFutureHull", "originalJointFutureKinds",
            "jointForecastFromOriginals", "originalJointFutureCouplings", "originalJointFutureEventMeasures")


def _capture(src, stem, obj):
    # The document grammar preserves object order, including the order of fields inside unit charts.
    raw = json.dumps(obj, separators=(",", ":"), ensure_ascii=True).encode("ascii")
    declarations, names = wire_document_native.render_document(stem, raw, source_limit=src.lines.remaining)
    src.lines.extend(declarations)
    src.audits.extend(f"{flow.NAMESPACE}.{name}" for name in names)


def publish_instruments(src, adopted, *, field, minimum, input_name, charts_name, extra_fields=()):
    """Bind the ordered intervals to the reported source instruments and their unit charts."""
    finding, budget = src.finding, src.budget
    issued = finding[field]
    require(type(adopted) is dict and adopted.keys() == {"dependence", "readings"} and type(issued) is dict
            and issued.keys() == adopted.keys() and issued["dependence"] == adopted["dependence"] == DEPENDENCE, flow.BINDING)
    requests, readings = adopted["readings"], issued["readings"]
    require(type(readings) is list and type(requests) is list and minimum <= len(requests) == len(readings) <= 8, flow.BINDING)
    charts, widths, metadata = [], [], []
    channels = set()
    for spec, row in zip(requests, readings, strict=True):
        budget.tick()
        require(type(spec) is dict and spec.keys() == {"channel", "unit", "lower", "upper"} and type(row) is dict
                and row.keys() == {*spec, "canonical_interval", "triangular_half_width", "instrument_source", "calibration_digest",
                                   "registered_unit", "original_reading_unit", "original_absolute_error", *extra_fields}
                and all(row[k] == spec[k] for k in spec), flow.BINDING)
        name = spec["channel"]
        require(name in finding["withheld_channels"] and name not in channels and name in finding["instruments"], flow.BINDING)
        channels.add(name)
        sensor = finding["instruments"][name]
        require(row["instrument_source"] == sensor["source"] and row["calibration_digest"] == finding["calibrations"][name]
                and all(row[k] == sensor[k] for k in ("calibration_digest", "triangular_half_width", "registered_unit",
                                                      "original_reading_unit", "original_absolute_error")), flow.BINDING)
        charts.append([row[k] for k in ("unit", "registered_unit", "original_reading_unit", "original_absolute_error")])
        widths.append(polygon._q(row["triangular_half_width"], budget))
        metadata.append("(" + ",".join((joint._string(name), polygon._q(row["lower"], budget),
                                        polygon._q(row["upper"], budget), polygon._band(row["canonical_interval"], budget),
                                        joint._string(row["instrument_source"]), joint._string(row["calibration_digest"]))) + ")")
    _capture(src, input_name, adopted)
    _capture(src, charts_name, charts)
    return joint._list(metadata), joint._list(widths)


def instrument_charts(name, registration, model):
    return [
        f"def {name} (r : Value) (docs : Materials) : Option Value := do",
        f"  let qs ← {registration} r docs",
        f'  let sensors ← jointField (← docs.lookup {model}) "channels"',
        "  let charts ← qs.mapM fun q => do",
        "    let sensor ← jointField sensors q.channel", "    let reading ← docs.lookup q.source",
        '    return Value.array [q.chart,← jointField sensor "unit",← jointField reading "unit",← jointField reading "absolute_error"]',
        "  return Value.array charts",
    ]


def emit(src, request):
    adopted = request[INPUT]
    finding, lines, budget = src.finding, src.lines, src.budget
    require(finding["joint_future_reading_method"] == METHOD
            and finding["future_reading_marginal_noise_law"] == "centered-triangular-given-history-and-fit/v1"
            and finding["future_reading_conditional_independence_assumed"] is False, flow.BINDING)
    fields, widths = publish_instruments(src, adopted, field=INPUT, minimum=2,
                                        input_name="publishedJointFutureInput", charts_name="publishedJointCharts")
    optional = lambda v: polygon._optional(v, lambda b: polygon._band(b, budget))
    rows = polygon._quoted_map(finding["histories"], lambda w: "(" + ",".join(polygon._band(w[k], budget) for k in
                               ("joint_future_reading_event_mass", "joint_future_reading_complement_mass")) + ")")
    reports = polygon._quoted_map(finding["posteriors"], lambda r: optional(r["joint_future_reading_probability"]))
    hull = optional(finding["joint_future_reading_probability_over_priors"])
    wrapper, model, target = map(joint._string, (src.wrapper, src.model_id, finding["target_id"]))
    overall, individual = map(joint._string, (finding["result_kind"], finding["joint_future_reading_result_kind"]))
    lines.extend([
        "def jointField (v : Value) (key : String) : Option Value := do",
        "  let .object fs := v | none", "  fs.lookup key",
        "def jointRegistration (r : Value) (docs : Materials) := do",
        f"  let wrapper ← docs.lookup {wrapper}", f"  let model ← docs.lookup {model}",
        f"  {MODULE}.registration r wrapper model",
        *instrument_charts("jointCharts", "jointRegistration", model),
        f"def publishedJointWidths : List ℚ := {widths}",
        f"def publishedJointRows : {predictive.MODULE}.Rows := {rows}",
        f"def publishedJointReports : {predictive.MODULE}.Reports := {reports}",
        f"def publishedJointHull : Option Band := {hull}",
        "def jointMassChecks (r : Value) (docs : Materials) := do",
        "  let s ← study r docs", "  let qs ← jointRegistration r docs",
        f"  return {MODULE}.rowsOK s (posteriorWorld r docs) qs publishedJointWidths publishedJointRows",
        "def jointReport (r : Value) (docs : Materials) := do",
        "  let s ← study r docs", f"  {predictive.MODULE}.report s publishedJointRows",
        "def jointKinds (r : Value) (docs : Materials) := do",
        "  let s ← study r docs", "  let fitted ← s.kind", "  let reports ← jointReport r docs",
        f"  return ({predictive.MODULE}.kind fitted reports,{MODULE}.predictionKind reports)"])
    claims = []

    def claim(name, expression, *, wire=False):
        local = expression("requestValue", "originalValues")
        if wire:
            lines.append(f"theorem {name} : {local} := by rfl")
            src.audit(name)
        else:
            src.checked(name, local)
        claims.append((name, expression("r", "docs")))

    claim("originalJointFutureInputs", lambda r, docs: f'jointField {r} "{INPUT}" = some publishedJointFutureInputValue', wire=True)
    claim("originalJointFutureRegistration", lambda r, docs:
          f"(jointRegistration {r} {docs}).map (fun qs => qs.map (fun q => "
          f"(q.channel,q.lower,q.upper,q.interval,q.source,q.calibration))) = some {fields}")
    claim("originalJointFutureInstrumentCharts", lambda r, docs: f"jointCharts {r} {docs} = some publishedJointChartsValue", wire=True)
    claim("originalJointFutureMasses", lambda r, docs: f"jointMassChecks {r} {docs} = some true")
    claim("originalJointFutureReports", lambda r, docs: f"jointReport {r} {docs} = some publishedJointReports")
    claim("originalJointFutureHull", lambda r, docs: f"(jointReport {r} {docs}).map {predictive.MODULE}.hull = some publishedJointHull")
    claim("originalJointFutureKinds", lambda r, docs: f"jointKinds {r} {docs} = some ({overall},{individual})")
    lines.extend([
        "def jointForecast (r : Value) (docs : Materials) : Prop :=",
        "  ∀ s qs, study r docs = some s → jointRegistration r docs = some qs →",
        f"    {MODULE}.Sound s (posteriorWorld r docs) qs publishedJointWidths publishedJointRows",
        "def jointEventMeasures (r : Value) (docs : Materials) : Prop :=",
        "  ∀ s qs, study r docs = some s → jointRegistration r docs = some qs →",
        f"    {EVENT}.EventMeasures s (posteriorWorld r docs) qs publishedJointWidths publishedJointRows",
        "private theorem jointForecastCertificates :",
        "    ∀ s qs, study requestValue originalValues = some s → jointRegistration requestValue originalValues = some qs →",
        f"      {MODULE}.Sound s (posteriorWorld requestValue originalValues) qs publishedJointWidths publishedJointRows ∧",
        f"      {EVENT}.EventMeasures s (posteriorWorld requestValue originalValues) qs publishedJointWidths publishedJointRows := by",
        "  intro s qs hs hq",
        "  have weights : s.registeredWeightsOK = true := by",
        "    change recovered = some s at hs", "    simpa [hs] using originalWeightsOK",
        "  have geometry : s.geometry = true := by",
        "    change recovered = some s at hs", "    simpa [hs] using originalGeometry",
        f"  have replay : {MODULE}.rowsOK s (posteriorWorld requestValue originalValues) qs publishedJointWidths publishedJointRows = true := by",
        "    simpa [jointMassChecks,hs,hq] using originalJointFutureMasses",
        f"  cases hm : originalValues.lookup {model} with",
        "  | none => simp [study,hm] at hs", "  | some model =>",
        f"    have parsed : SciCert.UQ.CoupledPosteriorOriginals.reconstruct (n := {len(src.axes)})",
        f"        requestValue model {wrapper} {target} (fun fit name pin => recoverWorld fit originalValues name pin) = some s := by",
        "      simpa [study,hm] using hs",
        f"    have forecast := {MODULE}.reconstructed_prediction parsed weights replay",
        f"    exact ⟨forecast,{EVENT}.reconstructed_events parsed geometry forecast⟩",
        "theorem jointForecastFromOriginals : jointForecast requestValue originalValues :=",
        "  fun s qs hs hq => (jointForecastCertificates s qs hs hq).1",
        "theorem originalJointFutureEventMeasures : jointEventMeasures requestValue originalValues :=",
        "  fun s qs hs hq => (jointForecastCertificates s qs hs hq).2"])
    src.audit("jointForecastFromOriginals")
    claims.append(("jointForecastFromOriginals", "jointForecast r docs"))
    src.audit("originalJointFutureEventMeasures")
    claims.append(("originalJointFutureEventMeasures", "jointEventMeasures r docs"))
    lines.extend([
        "def jointCouplings (r : Value) (docs : Materials) : Prop :=",
        "  ∀ s qs, study r docs = some s → jointRegistration r docs = some qs → ∀ row ∈ s.worlds,",
        "    ∃ w, posteriorWorld r docs row.name row.lawPin = some w ∧",
        "      ∃ m : SciCert.UQ.CoupledPosteriorPhysicalMoments.ForecastModel w s.withheld,",
        f"        {CANONICAL}.IsCanonical w s.withheld m.toWorldModel ∧",
        f"        Nonempty ({LAW}.Coupling ({MODULE}.instruments qs publishedJointWidths) m.calibrated)",
        "theorem originalJointFutureCouplings : jointCouplings requestValue originalValues := by",
        "  intro s qs hs hq row member",
        "  exact (jointForecastFromOriginals s qs hs hq).canonical row member"])
    src.audit("originalJointFutureCouplings")
    claims.append(("originalJointFutureCouplings", "jointCouplings r docs"))
    return claims


def receipt(audits):
    require(all(f"{flow.NAMESPACE}.{name}" in audits for name in (*EXPECTED, "originalCoupledPosterior")), flow.BINDING)
    return {"original_joint_future_reading_registration_kernel_checked": True,
            "original_joint_future_reading_world_masses_kernel_checked": True,
            "original_frechet_joint_future_probability_kernel_checked": True,
            "original_joint_future_reading_coupling_exists_kernel_checked": True,
            "original_joint_forecast_event_measure_kernel_checked": True}
