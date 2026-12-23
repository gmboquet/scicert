"""Original-byte replay for a mixture of chronology priors conditional on the physical world."""
from scicert.core.codec import decode
from scicert.core.errors import require
from scicert.evidence import coupled_history
from . import calibrated_posterior_native as polygon, coupled_history_native as flow, joint_identification_native as joint


REGISTRATION = "SciCert.UQ.CoupledChronologyOriginals"
PRIOR = "SciCert.UQ.CoupledChronologyPrior"
MODULE = "SciCert.UQ.CoupledChronologyMixture"
WINDOW = "SciCert.UQ.CoupledLagWindowMeasure"
CANONICAL = "SciCert.UQ.CoupledPosteriorCanonical"
EVENTS = "SciCert.UQ.LikelihoodMixtureEvents"
POSTERIOR_LAW = "SciCert.UQ.CoupledChronologyPosteriorLaw"
MODULES = (WINDOW, REGISTRATION, PRIOR, MODULE, "SciCert.UQ.LikelihoodMixtureMeasure", EVENTS, CANONICAL, POSTERIOR_LAW)
METHODS = (WINDOW + ".original_world_masses", PRIOR + ".component_probability", PRIOR + ".conditional_component",
           PRIOR + ".world_probability", PRIOR + ".world_sound", PRIOR + ".world_partition",
           PRIOR + ".world_likelihood_integrable", MODULE + ".kind_exact", MODULE + ".reconstructed_mixture",
           CANONICAL + ".exists_canonical", CANONICAL + ".calibratedInput_originalGraph",
           EVENTS + ".joint_section", EVENTS + ".posterior_section",
           POSTERIOR_LAW + ".reconstructed_posterior")
BINDING = "COUPLED_CHRONOLOGY_POSTERIOR_BINDING"
INSTRUMENT_PINS_AUDIT = "sourceInstrumentPins"
WORLD_TARGET_CLAIM = "original_world_target_mixture_enclosure_kernel_checked"
WORLD_TARGET_AUDITS = ("sourceWorldTargetReports", "sourceWorldTargetKind", "sourceWorldMixtureTarget",
                       "sourceWorldMixtureTargetKind", "originalWorldTargetSound")
WORLD_RANGE_CLAIM = "world_target_range_attainment_kernel_checked"
WORLD_RANGE_EXACT_CLAIM = "exact_world_target_range_kernel_checked"
WORLD_RANGE_AUDITS = ("sourceWorldTargetRange", "sourceWorldTargetRangeStatus", "originalWorldTargetRangeSound")


def _registration(src):
    f = src.finding
    prior = f["chronology_prior"]
    names = sorted(prior["windows"])
    require(f["law"] == coupled_history.CHRONOLOGY_LAW and set(prior["world_weights"]) == src.laws.keys()
            and all(set(weights) == set(names) for weights in prior["world_weights"].values()), BINDING)
    rational = lambda v: polygon._q(v, src.budget)
    windows = polygon._quoted_map(prior["windows"], lambda v: polygon._band(v, src.budget))
    weights = polygon._quoted_map(prior["world_weights"], lambda row: polygon._quoted_map(row, rational))
    roster = polygon._quoted_map(f["histories"], lambda row: joint._string(row["dynamics"]))

    def history_weights(scenario):
        weights = scenario["prior"]
        require(weights.keys() == src.laws.keys(), BINDING)
        return joint._list(f'(("",{joint._string(w)}),{rational(weights[w])})' for w in src.laws)

    priors = polygon._quoted_map(f["posteriors"], history_weights)
    event = polygon._band([f["target_event"][key] for key in ("lower", "upper")], src.budget)
    values = [joint._string(prior["first"]), joint._string(prior["second"]), windows, weights, roster, priors,
              event, flow.strings(sorted(f["withheld_channels"])), str(f["steps"])]
    return "⟨" + ",".join(values) + "⟩"


def _probabilities(src):
    finding, budget = src.finding, src.budget
    band = lambda v: polygon._band(v, budget)

    def world(row):
        components = row["component_masses"]
        windows = finding["chronology_prior"]["windows"]
        require(components.keys() == windows.keys(), BINDING)

        def component(k):
            record = components[k]
            require(set(record) == {"prior_mass", "evidence", "event", "complement"}, BINDING)
            masses = ",".join(band(record[key]) for key in ("evidence", "event", "complement"))
            return f"({joint._string(k)},⟨{band(windows[k])},{polygon._q(record['prior_mass'], budget)},⟨{masses}⟩⟩)"
        by_window = joint._list(component(k) for k in sorted(windows))
        summary = ",".join(band(row[k]) for k in ("evidence", "event_mass", "complement_mass"))
        return f"⟨{by_window},{summary}⟩"

    src.lines.append(f"def worldMasses : {MODULE}.Rows := {polygon._quoted_map(finding['histories'], world)}")
    publish_reports(src.lines, finding, src.laws.keys(), budget)


def publish_reports(lines, finding, worlds, budget):
    band = lambda v: polygon._band(v, budget)

    def world_bands(value):
        require(value.keys() == worlds, BINDING)
        return polygon._quoted_map(value, band)

    def report(row):
        values = [joint._string(row["status"]), band(row["evidence"]), polygon._optional(row["target_event_probability"], band),
                  polygon._optional(row["world_probabilities"], world_bands)]
        return "⟨" + ",".join(values) + "⟩"

    lines.extend([
        f"def publishedScenarios : {MODULE}.Reports := {polygon._quoted_map(finding['posteriors'], report)}",
        f"def publishedTarget : Option (ℚ × ℚ) := {polygon._optional(finding['target_event_probability_over_priors'], band)}",
        "def publishedWorlds : Option (List (String × (ℚ × ℚ))) := "
        + polygon._optional(finding["world_probabilities_over_priors"], world_bands),
    ])


def _sensor_reports(src, i, name, ids):
    finding = src.finding
    errors, ages = finding["propagated_error_bounds"][name], finding["probe_age_bounds_seconds"][name]
    traces = finding["ode_traces"][src.laws[name]]
    require(ages["target"] == traces["target"]["age_bounds"] and set(ages["channels"]) == set(src.channels)
            and set(errors["channels"]) == set(src.channels) and set(finding["instruments"]) == set(src.channels), BINDING)
    def physical_input(trace):
        return {"approximation_error": trace["reduction_error"], "structural_discrepancy": trace["structural_error"]}
    require(errors["target"] == physical_input(traces["target"]), BINDING)
    expected = []
    for key in src.channels:
        trace, row = traces["channels"][key], errors["channels"][key]
        sensor = finding["instruments"][key]
        require(row["physical_input"] == physical_input(trace) and ages["channels"][key] == trace["age_bounds"]
                and sensor["role"] == ("withheld" if key in finding["withheld_channels"] else "fit"), BINDING)
        output = row["calibrated_output"]
        values = [output[field] for field in ("max_abs_slope", "reduction_error", "structural_error",
                                               "calibration_discrepancy", "solver_error", "chronology_error",
                                               "physical_structural_contribution")]
        values.extend([*sensor["registered_age_seconds"], sensor["triangular_half_width"]])
        if sensor["role"] == "fit":
            values.append(sensor["observed_value"])
        expected.append(f"({joint._string(key)},{joint._list(polygon._q(v, src.budget) for v in values)})")
    summary = f"publishedSensorSummary{i}"
    src.lines.append(f"def {summary} : List (String × List ℚ) := {joint._list(expected)}")
    label = f"registeredCalibrations{i}"
    src.checked(label, f"((checkedWorld{i}.bind fun w => sensorReport w publishedPrior).map Prod.fst) = some {summary}")
    return label, (f"(((mixtureWorld r docs {ids}).bind fun w => sensorReport w publishedPrior).map Prod.fst)"
                   f" = some {summary}")


def _instrument_pins(src, wrapper, model):
    instruments = src.finding["instruments"]
    require(instruments.keys() == set(src.channels), BINDING)
    rows = []
    for name in src.channels:
        src.budget.tick()
        instrument = instruments[name]
        pins = (name, instrument["source"], instrument["calibration_digest"])
        rows.append("(" + ",".join(map(joint._string, pins)) + ")")
    src.lines.extend([
        f"def publishedInstrumentPins : List (String × String × String) := {joint._list(rows)}",
        "def registeredInstrumentPins (docs : Materials) : Option (List (String × String × String)) := do",
        f"  let .object w ← docs.lookup {wrapper} | none",
        f"  let .object m ← docs.lookup {model} | none",
        '  let .object calibrations ← Fields.field? w "calibrations" | none',
        '  let .object channels ← Fields.field? m "channels" | none',
        f"  ({flow.strings(src.channels)} : List String).mapM fun name => do",
        "    let .object channel ← Fields.field? channels name | none",
        '    let .string reading ← Fields.field? channel "source" | none',
        "    let .string calibration ← Fields.field? calibrations name | none",
        "    return (name,reading,calibration)",
    ])
    claim = "registeredInstrumentPins docs = some publishedInstrumentPins"
    src.checked(INSTRUMENT_PINS_AUDIT, claim.replace("docs", "originalValues", 1))
    return INSTRUMENT_PINS_AUDIT, claim


def _world_targets(src, claim):
    finding = src.finding
    reports = finding["world_target_posteriors"]
    require(reports.keys() == src.laws.keys(), BINDING)

    def optional(value):
        return polygon._optional(value, lambda band: polygon._band(band, src.budget))

    def view(row):
        require(row.keys() == {"status", "target_event_probability"}, BINDING)
        return "⟨" + joint._string(row["status"]) + "," + optional(row["target_event_probability"]) + "⟩"

    report, kind, family, family_kind, sound = WORLD_TARGET_AUDITS
    src.lines.extend([
        f"def publishedWorldTargets : List (String × {MODULE}.WorldTargetView) := {polygon._quoted_map(reports, view)}",
        "def publishedWorldMixtureTarget : Option (ℚ × ℚ) := "
        + optional(finding["target_event_probability_over_world_mixtures"]),
    ])
    claim(report, lambda _r, _d: f"{MODULE}.worldTargetReports worldMasses = publishedWorldTargets")
    classification = joint._string(finding["world_target_result_kind"])
    claim(kind, lambda _r, _d: f"{MODULE}.worldTargetKind worldMasses = {classification}")
    claim(family, lambda _r, _d: f"{MODULE}.worldMixtureTarget worldMasses = publishedWorldMixtureTarget")
    classification = joint._string(finding["world_mixture_target_result_kind"])
    claim(family_kind, lambda _r, _d: f"{MODULE}.worldMixtureTargetKind worldMasses = {classification}")
    src.lines.extend([
        "def worldTargetSound (r : Value) (docs : Materials) : Prop :=",
        "  ∀ q, declaredPrior r docs = some q →",
        f"    {POSTERIOR_LAW}.WorldMixtureTargetSound q (mixtureWorld r docs) worldMasses",
        f"theorem {sound} : worldTargetSound requestValue originalValues := by",
        "  intro q registered",
        f"  exact {POSTERIOR_LAW}.reconstructed_world_mixture_target q _ worldMasses (originalMixtureSound q registered).1",
    ])
    src.audit(sound)
    return sound, "worldTargetSound r docs"


def _world_target_range(src, claim):
    finding, budget = src.finding, src.budget
    bounds = finding["world_mixture_probability_range"]
    witnesses = finding["world_mixture_range_witnesses"]
    lower, upper = (bounds["attainable_" + name + "_bound"] for name in ("lower", "upper"))
    require(type(bounds["exact"]) is bool and type(lower) is list and len(lower) <= 1
            and (upper is None or (type(upper) is list and len(upper) <= 1)), BINDING)
    indices = {name: i for i, name in enumerate(sorted(src.laws))}
    anchors = names = "none"
    if witnesses is not None:
        require(type(witnesses) is dict and witnesses.keys() == {"lower", "upper"}
                and all(type(name) is str and name in indices for name in witnesses.values()), BINDING)
        first, last = witnesses["lower"], witnesses["upper"]
        anchors = f"some (⟨{indices[first]},by decide⟩,⟨{indices[last]},by decide⟩)"
        names = f"some ({joint._string(first)},{joint._string(last)})"

    def band(item):
        return polygon._band(item, budget)

    lower_value = polygon._optional(lower[0] if lower else None, band)
    upper_value = polygon._optional(upper, lambda items: joint._list(map(band, items)))
    exact = str(bounds["exact"]).lower()
    status = joint._string(finding["world_mixture_range_status"])
    report, classification, sound = WORLD_RANGE_AUDITS
    src.lines.extend([
        f"def publishedWorldAnchors : Option ({MODULE}.WorldTargetAnchors worldMasses) := {anchors}",
        f"def publishedWorldTargetRange : {MODULE}.WorldTargetRange := ⟨{lower_value},{upper_value},{exact},{names}⟩",
    ])
    computed = f"{MODULE}.worldTargetRange worldMasses publishedWorldAnchors"
    claim(report, lambda _r, _d: f"{computed} = publishedWorldTargetRange")
    claim(classification, lambda _r, _d: f"{MODULE}.worldTargetRangeStatus ({computed}) = {status}")
    src.lines.extend([
        "def worldTargetRangeSound (r : Value) (docs : Materials) : Prop :=",
        "  ∀ q, declaredPrior r docs = some q →",
        f"    {POSTERIOR_LAW}.WorldTargetRangeSound q (mixtureWorld r docs) worldMasses publishedWorldAnchors",
        f"theorem {sound} : worldTargetRangeSound requestValue originalValues := by",
        "  intro q registered",
        f"  exact {POSTERIOR_LAW}.reconstructed_world_target_range q _ worldMasses publishedWorldAnchors",
        "    (originalMixtureSound q registered).1 (originalWorldTargetSound q registered)",
    ])
    src.audit(sound)
    return sound, "worldTargetRangeSound r docs"


def render_study(selected, request, adopted_digest, attachments, budget, *, adopted=None):
    require(selected.category == "inference" and selected.profile == "measurement_inference.coupled_history_posterior", BINDING)
    code, audits, finding = render_value(selected.value, request, adopted_digest, attachments, budget,
                                         adopted=adopted, certify_windows=True)
    return code, audits, finding, selected.module_lock_sha256


def render_value(value, request, adopted_digest, attachments, budget, *, adopted=None, include_imports=True,
                 shared_documents=None, evaluated=None, certify_windows=False, certify_order_windows=False):
    if adopted is None:
        adopted = decode(request, budget.limits)
    fmt = adopted.get("format") if type(adopted) is dict else None
    require(type(fmt) is str and fmt in coupled_history.CHRONOLOGY_FORMATS, BINDING)
    component = fmt == coupled_history.COMPONENT_REQUEST
    forecast = fmt in coupled_history.CHRONOLOGY_FORECAST_REQUESTS
    modes = fmt in coupled_history.MODE_ROSTER_REQUESTS
    joint_forecast = fmt == coupled_history.CHRONOLOGY_JOINT_REQUEST
    joint_order = joint_forecast and adopted.get("report_temporal_order") is True
    imports = (POSTERIOR_LAW,)
    ordinary_window = fmt in (coupled_history.CHRONOLOGY_REQUEST, coupled_history.CHRONOLOGY_FORECAST_REQUEST)
    if certify_windows and (ordinary_window or joint_forecast or (modes and certify_order_windows)):
        from . import calibration_chronology_cells_native as cells
        imports += (cells.MODULE, cells.JOINT_MODULE) if joint_forecast else (cells.MODULE,)
    else:
        cells = None
    registration = REGISTRATION
    if component:
        from . import coupled_component_native
        imports += coupled_component_native.MODULES
        registration = coupled_component_native.ORIGINALS
    elif modes:
        from . import coupled_chronology_order_native, coupled_component_native
        imports += coupled_component_native.MODULES[1:]
    if forecast:
        from . import coupled_chronology_forecast_native
        imports += (coupled_chronology_forecast_native.MODULE,)
        registration = coupled_chronology_forecast_native.ORIGINALS
    if joint_forecast:
        from . import coupled_chronology_joint_forecast_native
        imports += (coupled_chronology_joint_forecast_native.MODULE,)
        registration = coupled_chronology_joint_forecast_native.ORIGINALS
    src = flow._Study(value, request, adopted_digest, attachments, budget, posterior=True, imports=imports,
                      posterior_registration=registration, include_imports=include_imports,
                      shared_documents=shared_documents, evaluated=None if evaluated is None else (evaluated, {}))
    f = src.finding
    require(f["format"] == coupled_history.CHRONOLOGY_FORMATS[fmt], BINDING)
    wrapper, model, target = map(joint._string, (src.wrapper, src.model_id, f["target_id"]))
    if component:
        src.lines.extend([
            "def componentRegistration (r : Value) (docs : Materials) := do",
            f"  let m ← docs.lookup {model}", f"  {registration}.registration r m {wrapper} {target}",
            "def declaredPrior (r : Value) (docs : Materials) := (componentRegistration r docs).map Prod.fst",
        ])
    elif forecast or joint_forecast:
        src.lines.extend([
            "def forecastRegistration (r : Value) (docs : Materials) := do",
            f"  let w ← docs.lookup {wrapper}", f"  let m ← docs.lookup {model}",
            f"  {registration}.registration r w m {wrapper} {target}",
            "def declaredPrior (r : Value) (docs : Materials) := (forecastRegistration r docs).map Prod.fst",
            "def futureRegistration (r : Value) (docs : Materials) := (forecastRegistration r docs).map Prod.snd",
        ])
    else:
        src.lines.extend([
            f"def declaredPrior (r : Value) (docs : Materials) : Option {registration}.Registration := do",
            f"  let m ← docs.lookup {model}", f"  {registration}.registration r m {wrapper} {target}",
        ])
    src.lines.extend([
        "def mixtureWorld (r : Value) (docs : Materials) (name pin : String) := do",
        f"  let fit ← {registration}.setRequest? r", "  recoverWorld fit docs name pin",
        f"def publishedPrior : {REGISTRATION}.Registration := {_registration(src)}",
        f"def sensorReport {{n}} (w : {flow.ORIGINALS}.World n) (q : {REGISTRATION}.Registration) "
        ": Option (List (String × List ℚ) × (Bool × Bool)) := do",
        "  let base ← SciCert.UQ.CalibratedPosteriorStudy.physicalDomain w.box w.restrictions",
        "  let reports ← (w.channels.stableSort (fun a b => a.name ≤ b.name)).mapM fun c => do",
        "    let fitted := !q.withheld.contains c.name",
        "    let s := SciCert.UQ.CoupledPosteriorOriginals.sensorOf c fitted",
        "    let p ← SciCert.UQ.CalibratedPolygonPosterior.prepareCurve base s",
        "    let e := p.val.errors", "    let observed := c.calibration.readingBand",
        "    let parts := [e.slope,e.reduction,e.structural,e.calibration,e.slope*c.probe.solverError,"
        "e.slope*c.probe.chronologyError,e.slope*c.probe.structural,c.calibration.ageBand.1,c.calibration.ageBand.2,"
        "(observed.2-observed.1)/2]",
        "    let values := parts ++ (if fitted then [(observed.1+observed.2)/2] else [])",
        "    return ((c.name,values),(e.reduction == 0 && e.structural == 0,"
        "c.response.reduction == 0 && c.response.structural == 0))",
        "  let targetZero := w.target.reduction == 0 && w.target.structural == 0",
        "  return (reports.map Prod.fst,(targetZero && reports.all (fun c => c.2.1),"
        "targetZero && reports.all (fun c => c.2.2)))",
        "def mixtureRadii (r : Value) (docs : Materials) : Option (Bool × Bool) := do",
        "  let q ← declaredPrior r docs",
        "  let flags ← q.roster.mapM fun (name,pin) => do",
        "    let w ← mixtureWorld r docs name pin",
        "    return (← sensorReport w q).2",
        "  return (flags.all Prod.fst,flags.all Prod.snd)",
    ])
    claims = [_instrument_pins(src, wrapper, model)]
    for i, (name, pin) in enumerate(src.laws.items()):
        ids = joint._string(name) + " " + joint._string(pin)
        src.lines.append(f"def checkedWorld{i} := mixtureWorld requestValue originalValues {ids}")
        if dynamics := src.trace(i, name, pin):
            proof, predicate = dynamics
            claims.append((proof, f"{predicate} (mixtureWorld r docs {ids})"))
        claims.append(_sensor_reports(src, i, name, ids))
        label = f"originalNominalReadings{i}"
        predicate = f"nominalReadings{i}"
        n = len(src.axes)
        src.lines.extend([
            f"def {predicate} (r : Value) (docs : Materials) : Prop :=",
            f"  ∀ w : {flow.ORIGINALS}.World {n}, mixtureWorld r docs {ids} = some w →",
            f"  {CANONICAL}.ready w = true → ∀ c ∈ w.channels,",
            f"  ∀ z, SciCert.Statistics.AffineFeasibility.Fits {n} w.prior z →",
            f"    c.calibration.originalGraph ({flow.ORIGINALS}.signal c.probe z (w.law.trajectory z) 0)",
            f"      ({CANONICAL}.calibratedInput w c z)",
            f"theorem {label} : {predicate} requestValue originalValues := by",
            "  intro w _ ready c member z fits",
            f"  exact {CANONICAL}.calibratedInput_originalGraph w (by decide) ready c member z fits",
        ])
        src.audit(label)
        claims.append((label, f"{predicate} r docs"))
    _probabilities(src)
    src.lines.extend([
        "def mixtureChecks (r : Value) (docs : Materials) : Option Bool := do", "  let q ← declaredPrior r docs",
        f"  return {MODULE}.rowsOK q (mixtureWorld r docs) worldMasses",
        "def originalCalibrationCoverage (r : Value) (docs : Materials) : Option Bool := do",
        "  let q ← declaredPrior r docs",
        f"  return {POSTERIOR_LAW}.canonicalChecks q (mixtureWorld r docs) worldMasses",
        "def mixtureReports (r : Value) (docs : Materials) :=",
        f"  (declaredPrior r docs).map fun q => {MODULE}.report q worldMasses",
    ])

    def claim(label, predicate):
        src.checked(label, predicate("requestValue", "originalValues"))
        claims.append((label, predicate("r", "docs")))

    claim("sourcePrior", lambda r, d: f"declaredPrior {r} {d} = some publishedPrior")
    flags = [str(f[k]).lower() for k in ("effective_sensor_and_target_radii_zero",
                                          "physical_response_reduction_and_structural_radii_zero")]
    claim("originalRadii", lambda r, d: f"mixtureRadii {r} {d} = some ({','.join(flags)})")
    claim("sourceMasses", lambda r, d: f"mixtureChecks {r} {d} = some true")
    claim("sourceCoverage", lambda r, d: f"originalCalibrationCoverage {r} {d} = some true")
    claim("sourceScenarios", lambda r, d: f"mixtureReports {r} {d} = some publishedScenarios")
    claim("sourceTargetHull", lambda r, d: f"(mixtureReports {r} {d}).map {MODULE}.hull = some publishedTarget")
    claim("sourceWorldHulls", lambda r, d: f"(mixtureReports {r} {d}).map ({MODULE}.worldHulls publishedPrior) = some publishedWorlds")
    fitted_kind = joint._string(f["fitted_result_kind"] if component or forecast or joint_forecast else f["result_kind"])
    claim("sourceResultKind", lambda r, d: f"(mixtureReports {r} {d}).map {MODULE}.kind = some {fitted_kind}")
    src.lines.extend([
        "def physicalMixture (r : Value) (docs : Materials) : Prop :=",
        "  ∀ q, declaredPrior r docs = some q →",
        f"    {MODULE}.Sound q (mixtureWorld r docs) worldMasses ∧ {POSTERIOR_LAW}.Sound q (mixtureWorld r docs) worldMasses",
        "theorem originalMixtureSound : physicalMixture requestValue originalValues := by", "  intro q hq",
        f"  have ok : {MODULE}.rowsOK q (mixtureWorld requestValue originalValues) worldMasses = true := by",
        "    simpa [mixtureChecks,hq] using sourceMasses",
        f"  have covered : {POSTERIOR_LAW}.canonicalChecks q (mixtureWorld requestValue originalValues) worldMasses = true := by",
        "    simpa [originalCalibrationCoverage,hq] using sourceCoverage",
        f"  exact ⟨{MODULE}.reconstructed_mixture q _ (by decide) worldMasses ok,",
        f"         {POSTERIOR_LAW}.reconstructed_posterior q _ (by decide) worldMasses ok covered⟩",
    ])
    src.audit("originalMixtureSound")
    if component:
        claims.extend(coupled_component_native.emit(src))
    elif modes:
        claims.extend(coupled_component_native.emit_roster(src))
        claims.extend(coupled_chronology_order_native.emit(src))
    if forecast:
        claims.extend(coupled_chronology_forecast_native.emit(src, adopted["future_reading"], modes=modes))
        if modes:
            claims.append(_world_targets(src, claim))
            claims.append(_world_target_range(src, claim))
    if joint_forecast:
        claims.extend(coupled_chronology_joint_forecast_native.emit(src, adopted))
    if joint_order:
        from . import coupled_chronology_order_native
        claims.extend(coupled_chronology_order_native.emit(src, labelled=False))
    if cells is not None:
        claims.append(cells.emit(src, forecast=forecast, ordered=modes or joint_order, rectangle=joint_forecast))
    src.finish("originalChronologyPosterior", [*claims, ("originalMixtureSound", "physicalMixture r docs")])
    return src.lines.source(), src.audits, f
