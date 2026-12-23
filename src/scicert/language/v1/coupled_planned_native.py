"""Reconstruct a planned physical experiment and both conditional target laws from original instruments."""
from scicert.core.errors import require
from scicert.evidence import coupled_history
from . import calibrated_posterior_native as polygon, coupled_history_native as flow
from . import coupled_joint_prediction_native as forecasts, joint_identification_native as joint

ORIGINALS = "SciCert.UQ.CoupledPlannedOriginals"
EXPERIMENT = "SciCert.UQ.CoupledPlannedExperiment"
REPORTS = "SciCert.UQ.CoupledPlannedReports"
VIEWS = "SciCert.UQ.CoupledCensoredReports"
LAW = "SciCert.UQ.CoupledPlannedLaw"
POSTERIOR = "SciCert.UQ.CoupledPlannedPosterior"
RESULT = coupled_history.PLANNED_RESULT
UTILITY = "SciCert.UQ.CoupledPlannedUtility"
BRIER = "SciCert.UQ.CoupledPlannedBrier"
SOURCE_IMPORTS = (UTILITY,)
MODULES = SOURCE_IMPORTS
METHODS = (ORIGINALS + ".registration_designs", ORIGINALS + ".planned_roles", ORIGINALS + ".reconstructed_roles",
           "SciCert.UQ.ProxyCalibrationOriginals.Result.planned_reading_supported",
           "SciCert.UQ.ProxyCalibrationOriginals.Result.planned_preimage_iff",
           "SciCert.UQ.CalibratedCensoredPosterior.cell_outcome_sound", "SciCert.UQ.CalibratedCensoredPosterior.replay_outcome_sound",
           "SciCert.UQ.CoupledCensoredEvent.outcomeHistory_eq", "SciCert.UQ.CoupledCensoredEvent.outcome_target",
           EXPERIMENT + ".reconstructed_experiment", VIEWS + ".named_bounds_for", LAW + ".reconstructed_masses",
           LAW + ".raw_partition", LAW + ".total_probability", LAW + ".target_probability", LAW + ".normalized_event",
           POSTERIOR + ".reconstructed_reports", BRIER + ".optimal", BRIER + ".expected_loss", BRIER + ".risk_reduction", BRIER + ".gain_unit",
           BRIER + ".gain_enclosed", BRIER + ".gainBand_range", UTILITY + ".expected_target_loss", UTILITY + ".reconstructed_utility")

_AUDITS = {
    "original_planned_instrument_registration_kernel_checked": ("plannedInput", "plannedInstruments", "plannedCharts",
                                                                "plannedWidths", "plannedSourceRosters"),
    "planned_brier_risk_reduction_kernel_checked": ("plannedBrierReports", "plannedBrierHull", "plannedBrierKind",
                                                   "plannedExperimentFromOriginals"),
    "planned_outcome_masses_kernel_checked": ("plannedOutcomeMasses",),
    "original_planned_outcome_partition_kernel_checked": ("plannedExperimentFromOriginals",),
    "planned_conditional_target_laws_kernel_checked": ("plannedExperimentFromOriginals",),
    "original_planned_reports_kernel_checked": ("forecastReport", "forecastHull", "forecastKind",
                                               "insideReport", "insideHull", "insideKind",
                                               "outsideReport", "outsideHull", "outsideKind"),
}


def emit(src, request):
    f, lines, budget = src.finding, src.lines, src.budget
    require(f["planned_outcomes_observed"] is False and f["withheld_observations_used_in_likelihood"] is False
            and f["planned_reading_marginal_noise_law"] == "centered-triangular-given-history-and-fit/v1"
            and f["planned_brier_method"] == "expected-optimal-binary-brier-risk-reduction/v1"
            and f["prospective_adoption_established"] is False and f["prospective_forecast_skill_established"] is False,
            flow.BINDING)
    field = "planned_readings"
    metadata, widths = forecasts.publish_instruments(src, request[field], field=field, minimum=1,
                                                     input_name="publishedPlan", charts_name="publishedPlanCharts")
    for query in request[field]["readings"]:
        sensor = f["instruments"][query["channel"]]
        require(sensor["role"] == "planned" and "observed_value" not in sensor, flow.BINDING)
    model, wrapper, target = map(joint._string, (src.model_id, src.wrapper, f["target_id"]))

    def band(value):
        return polygon._band(value, budget)

    def outcome_masses(w, side):
        masses = w["planned_outcome_masses"][side]
        return "(" + ",".join(band(masses[k]) for k in ("evidence", "event", "complement")) + ")"

    def view(p, side):
        if side is None:
            evidence, status, probability = p["normalizer"], p["status"], p["planned_reading_probability"]
        else:
            result = p["planned_outcomes"][side]
            evidence, status, probability = (result[k] for k in ("evidence", "status", "target_probability"))
        return "⟨" + ",".join((band(evidence), joint._string(status), polygon._optional(probability, band))) + "⟩"

    lines.extend([
        "def jointField (v : Value) (key : String) : Option Value := do",
        "  let .object fs := v | none", "  fs.lookup key",
        "def plannedRegistration (r : Value) (docs : Materials) := do",
        f"  let wrapper ← docs.lookup {wrapper}", f"  let model ← docs.lookup {model}",
        f"  {ORIGINALS}.registration r wrapper model (fun pin => docs.lookup pin)",
        *forecasts.instrument_charts("planCharts", "plannedRegistration", model),
        "def planWidths (r : Value) (docs : Materials) : Option (List ℚ) := do",
        "  let qs ← plannedRegistration r docs",
        f"  qs.mapM fun q => do {ORIGINALS}.designWidth q (← docs.lookup q.source)",
        f"def publishedPlanWidths : List ℚ := {widths}",
        "def planSourceRosters (r : Value) (docs : Materials) : Option (List String × List String) := do",
        "  let qs ← plannedRegistration r docs", f'  let .object chans ← jointField (← docs.lookup {model}) "channels" | none',
        "  let byName ← chans.mapM fun (name,spec) => do",
        '    let .string pin ← jointField spec "source" | none', "    return (name,pin)",
        "  let names := qs.map (fun q => q.channel)",
        "  let measured := (byName.filter (fun row => !names.contains row.1)).map Prod.snd",
        "  return ((qs.map (fun q => q.source)).mergeSort (fun a b => a ≤ b),measured.mergeSort (fun a b => a ≤ b))",
    ])
    for side, symbol in (("inside", "insideRows"), ("outside", "outsideRows")):
        rows = polygon._quoted_map(f["histories"], lambda w: outcome_masses(w, side))
        lines.append(f"def {symbol} : {VIEWS}.Rows := {rows}")
    lines.extend([
        "def planMassCheck (r : Value) (docs : Materials) := do",
        "  let s ← study r docs", "  let qs ← plannedRegistration r docs",
        f"  return {EXPERIMENT}.rowsOK s (posteriorWorld r docs) qs publishedPlanWidths insideRows outsideRows",
        f"def planReport (r : Value) (docs : Materials) (q : {REPORTS}.Question) := do",
        "  let s ← study r docs", f"  {REPORTS}.report s insideRows outsideRows q",
    ])
    claims = []

    def fact(name, statement, *, wire=False):
        closed = statement("requestValue", "originalValues")
        if wire:
            lines.append(f"theorem {name} : {closed} := by rfl")
            src.audit(name)
        else:
            src.checked(name, closed)
        claims.append((name, statement("r", "docs")))

    fact("plannedInput", lambda r, d: f'jointField {r} "planned_readings" = some publishedPlanValue', wire=True)
    fact("plannedInstruments", lambda r, d: f"(plannedRegistration {r} {d}).map (fun qs => qs.map (fun q => "
         f"(q.channel,q.lower,q.upper,q.interval,q.source,q.calibration))) = some {metadata}")
    fact("plannedCharts", lambda r, d: f"planCharts {r} {d} = some publishedPlanChartsValue", wire=True)
    fact("plannedWidths", lambda r, d: f"planWidths {r} {d} = some publishedPlanWidths")
    roles = "(" + flow.strings(f["planned_instrument_digests"]) + "," + flow.strings(f["measurement_digests"]) + ")"
    fact("plannedSourceRosters", lambda r, d: f"planSourceRosters {r} {d} = some {roles}")
    fact("plannedOutcomeMasses", lambda r, d: f"planMassCheck {r} {d} = some true")
    questions = ((None, "forecast", "forecast", "planned_reading_probability_over_priors", "planned_reading_result_kind"),
                 ("inside", "inside", "targetInside", "planned_target_probability_if_inside_over_priors", "planned_inside_result_kind"),
                 ("outside", "outside", "targetOutside", "planned_target_probability_if_outside_over_priors", "planned_outside_result_kind"))
    for side, stem, question, hull_field, kind_field in questions:
        published = polygon._quoted_map(f["posteriors"], lambda p: view(p, side))
        lines.append(f"def {stem}Views : {VIEWS}.Reports := {published}")
        hull = polygon._optional(f[hull_field], band)
        kind = joint._string(f[kind_field])
        fact(stem + "Report", lambda r, d: f"planReport {r} {d} .{question} = some {stem}Views")
        fact(stem + "Hull", lambda r, d: f"{VIEWS}.hull {stem}Views = {hull}")
        fact(stem + "Kind", lambda r, d: f"{VIEWS}.kind {stem}Views = {kind}")

    def score_view(prior):
        return "⟨" + ",".join((band(prior["normalizer"]), joint._string(prior["status"]),
                               polygon._optional(prior["planned_brier_improvement"], band))) + "⟩"

    scores = polygon._quoted_map(f["posteriors"], score_view)
    lines.append(f"def publishedPlanScores : {VIEWS}.Reports := {scores}")
    score_hull = polygon._optional(f["planned_brier_improvement_over_priors"], band)
    score_kind = joint._string(f["planned_brier_result_kind"])
    lines.append(f"def planScores (r : Value) (docs : Materials) := (study r docs).map (fun s => {UTILITY}.report s insideRows outsideRows)")
    fact("plannedBrierReports", lambda r, d: f"planScores {r} {d} = some publishedPlanScores")
    fact("plannedBrierHull", lambda r, d: f"{VIEWS}.hull publishedPlanScores = {score_hull}")
    fact("plannedBrierKind", lambda r, d: f"{VIEWS}.kind publishedPlanScores = {score_kind}")

    lines.extend([
        "def plannedExperiment (r : Value) (docs : Materials) : Prop :=",
        "  ∀ s qs, study r docs = some s → plannedRegistration r docs = some qs →",
        f"    {UTILITY}.Sound s (posteriorWorld r docs) qs publishedPlanWidths insideRows outsideRows",
        "theorem plannedExperimentFromOriginals : plannedExperiment requestValue originalValues := by",
        "  intro s qs hs hq",
        "  have geometry : s.geometry = true := by simpa [recovered,hs] using originalGeometry",
        "  have weights : s.registeredWeightsOK = true := by simpa [recovered,hs] using originalWeightsOK",
        f"  have checked : {EXPERIMENT}.rowsOK s (posteriorWorld requestValue originalValues) qs publishedPlanWidths insideRows outsideRows = true := by",
        "    simpa [planMassCheck,hs,hq] using plannedOutcomeMasses",
        f"  cases hm : originalValues.lookup {model} with",
        "  | none => simp [study,hm] at hs", "  | some model =>",
        f"    have parsed : SciCert.UQ.CoupledPosteriorOriginals.reconstruct (n := {len(src.axes)})",
        f"        requestValue model {wrapper} {target} (fun fit name pin => recoverWorld fit originalValues name pin) = some s := by",
        "      simpa [study,hm] using hs",
        f"    have experiment := {EXPERIMENT}.reconstructed_experiment parsed geometry checked",
        f"    exact {UTILITY}.reconstructed_utility ({POSTERIOR}.reconstructed_reports experiment weights) weights",
    ])
    src.audit("plannedExperimentFromOriginals")
    claims.append(("plannedExperimentFromOriginals", "plannedExperiment r docs"))
    return claims


def receipt(audits):
    required = {"originalCoupledPosterior", *(name for names in _AUDITS.values() for name in names)}
    require(all(f"{flow.NAMESPACE}.{name}" in audits for name in required), flow.BINDING)
    return dict.fromkeys(_AUDITS, True)
