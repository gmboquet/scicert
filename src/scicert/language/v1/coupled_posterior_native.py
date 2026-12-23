"""Original-byte coupled ODE posterior, including solver radii and named mixture bounds."""
from pathlib import Path

from scicert.core.codec import decode, raw_digest
from scicert.core.errors import require
from scicert.evidence import coupled_history
from scicert.core.owned_kernel import check_owned_source
from scicert.evidence import affine_history_integrals, bounded_affine_history_integrals, calibrated_proxy_integrals
from scicert.evidence import calibrated_proxy_posterior, continuous_history, physical_history_posterior
from scicert.numerics import affine_polygon, triangular_envelopes
from . import calibrated_posterior_native as polygon, coupled_history_native as flow, coupled_predictive_native as predictive
from . import joint_identification_native as joint, window_posterior_native as window

ORIGINALS = "SciCert.UQ.CoupledPosteriorOriginals"
STUDY = "SciCert.UQ.CalibratedPosteriorStudy"
STUDY_BOUNDS = "SciCert.UQ.CalibratedPosteriorStudyBounds"
DOMAIN = "SciCert.UQ.CoupledPosteriorDomain"
PRIOR = "SciCert.UQ.CoupledPosteriorPrior"
MEASURE = "SciCert.UQ.CoupledPosteriorMeasure"
PHYSICAL_MIXTURE = "SciCert.UQ.CoupledPosteriorPhysicalMixture"
MOMENT_BOUNDS = "SciCert.UQ.CalibratedMomentBounds"
MOMENT_MEASURE = "SciCert.UQ.CalibratedMomentMeasure"
PHYSICAL_MOMENTS = "SciCert.UQ.CoupledPosteriorPhysicalMoments"
WORLD_WEIGHTS = "SciCert.UQ.CoupledPosteriorWorldWeights"
ORDER_MEASURE = "SciCert.UQ.CalibratedOrderMeasure"
PHYSICAL_ORDER = "SciCert.UQ.CoupledPosteriorPhysicalOrder"


def _chronology(src, fields, band, q):
    f, lines = src.finding, src.lines
    order = f.get("temporal_order")
    if order is None:
        fields.append(("originalOrder", "recovered.map (fun s => s.order) = some none"))
        return []
    labels = tuple(k for k, _ in coupled_history.ORDER_FIELDS)
    names = tuple(order[k] for k in ("first", "second"))
    lag = order["second_minus_first_seconds"]
    require(names[0] != names[1] and set(names) <= set(src.channels) and set(lag["coefficients"]) == set(src.axes)
            and order["clock"] == "increasing-seconds-from-registered-datum", flow.BINDING)
    cols = [q(lag["coefficients"][axis]) for axis in src.axes]
    entry = "⟨" + ",".join([q(lag["constant"]), cols[0], cols[1] if len(cols) == 2 else "0"]) + "⟩"
    n = len(src.axes)
    a, b = map(joint._string, names)
    lines.extend([f"def publishedLag : SciCert.UQ.AffinePolygonMoments.Form := {entry}",
                  "def namedAges (r : Value) (docs : Materials) (name pin : String) := do",
                  f"  let fit ← {ORIGINALS}.setRequest? r", "  let w ← recoverWorld fit docs name pin",
                  f"  let a ← w.channels.find? (fun c => c.name == {a})",
                  f"  let b ← w.channels.find? (fun c => c.name == {b})",
                  "  return (a.probe.age,b.probe.age)"])
    conclusions = []
    for i, (world, pin) in enumerate(src.laws.items()):
        ids = joint._string(world) + " " + joint._string(pin)
        src.checked(f"lagFromClocks{i}", f"(namedAges requestValue originalValues {ids}).map "
                    f"(fun pair => {ORIGINALS}.ageLag {n} pair.1 pair.2) = some publishedLag")
        z = f"({ORIGINALS}.clocks x : Fin {n} → ℝ)"
        meaning = (f"∀ a b, namedAges r docs {ids} = some (a,b) → ∀ x : Fin 2 → ℝ, "
                   f"publishedLag.realValue x = b.value {z} - a.value {z} ∧ "
                   f"(0 < publishedLag.realValue x ↔ a.value {z} < b.value {z}) ∧ "
                   f"(publishedLag.realValue x = 0 ↔ a.value {z} = b.value {z})")
        label = f"originalReadingTimes{i}"
        predicate = f"readingTimes{i}"
        lines.extend([f"def {predicate} (r : Value) (docs : Materials) : Prop := {meaning}",
                      f"theorem {label} : {predicate} requestValue originalValues := by", "  intro a b h x",
                      f"  have eq : {ORIGINALS}.ageLag {n} a b = publishedLag := by simpa [h] using lagFromClocks{i}",
                      "  rw [← eq]", f"  have dimension : {n} = 1 ∨ {n} = 2 := by decide",
                      f"  exact ⟨{ORIGINALS}.original_lag_value dimension a b x,{ORIGINALS}.first_before_iff dimension a b x,"
                      f"{ORIGINALS}.tie_iff dimension a b x⟩"])
        src.audit(label)
        conclusions.append((label, f"{predicate} r docs"))
    fields.extend([("originalOrder", "recovered.map (fun s => s.order) = some (some ("
                    + ",".join(map(joint._string, names)) + "))"),
                   ("originalLag", "recovered.map (fun s => s.worlds.all (fun w => decide (w.lag = some publishedLag))) = some true")])
    mass_rows = []
    for name, world in sorted(f["histories"].items()):
        masses = world["temporal_order_masses"]
        require(set(masses) == set(labels), flow.BINDING)
        mass_rows.append(f"({joint._string(name)},{joint._list(band(masses[k]) for k in labels)})")
    lines.append(f"def orderMasses : List (String × List Band) := {joint._list(mass_rows)}")
    fields.append(("originalOrderMasses", "recovered.map (fun s => s.worlds.map (fun w => "
                   "(w.name,[w.integral.masses.before,w.integral.masses.after,w.integral.masses.ties]))) = some orderMasses"))
    hulls = f["temporal_order_probabilities_over_priors"]
    require(hulls is None or set(hulls) == set(labels), flow.BINDING)
    relation = order["almost_sure_relation"]
    require(relation in (*labels, None) and order["direction_established"] == (relation in labels[:2]), flow.BINDING)
    intervals = "none" if hulls is None else "some " + joint._list(band(hulls[k]) for k in labels)
    known = "none" if relation is None else "some " + joint._string(relation)
    fields.extend([("originalOrderEnclosures", f"recovered.bind (fun s => s.orderBounds) = some ({intervals})"),
                   ("originalOrderRelation", f"recovered.bind (fun s => s.relation) = some ({known})")])
    return conclusions


def _interval_driver(wire_format):
    if wire_format in (coupled_history.JOINT_FORECAST_REQUEST, coupled_history.JOINT_FORECAST_RESULT):
        from . import coupled_joint_prediction_native as driver
        return driver
    if wire_format in (coupled_history.CENSORED_REQUEST, coupled_history.CENSORED_RESULT):
        from . import coupled_censored_native as driver
        return driver
    if wire_format in (coupled_history.COMPARISON_REQUEST, coupled_history.COMPARISON_RESULT):
        from . import coupled_comparison_native as driver
        return driver
    if wire_format in (coupled_history.PLANNED_REQUEST, coupled_history.PLANNED_RESULT):
        from . import coupled_planned_native as driver
        return driver
    if wire_format in (coupled_history.PLANNED_COMPARISON_REQUEST, coupled_history.PLANNED_COMPARISON_RESULT):
        from . import coupled_planned_comparison_native as driver
        return driver
    return None


def render_study(selected, request, adopted_digest, attachments, budget, *, planned_release=None):
    adopted = decode(request, budget.limits)
    fmt = adopted.get("format") if type(adopted) is dict else None
    if planned_release is not None:
        require(type(fmt) is str and fmt in coupled_history.PLANNED_FORMATS, flow.BINDING)
    if type(fmt) is str and fmt in coupled_history.CHRONOLOGY_FORMATS:
        from . import coupled_chronology_native
        return coupled_chronology_native.render_study(selected, request, adopted_digest, attachments, budget, adopted=adopted)
    prediction = type(fmt) is str and fmt in coupled_history.PREDICTION_FORMATS
    interval_driver = _interval_driver(fmt)
    integrated = fmt == coupled_history.INTEGRATED_REQUEST
    windowed = fmt == coupled_history.LAG_WINDOW_REQUEST
    imports = (PHYSICAL_MOMENTS, PHYSICAL_ORDER, WORLD_WEIGHTS)
    if windowed:
        from . import coupled_lag_window_native as lag_window
        imports += (lag_window.MODULE,)
    if prediction:
        imports += (predictive.MODULE,)
    if interval_driver:
        imports += interval_driver.SOURCE_IMPORTS
    if planned_release is not None:
        from . import coupled_planned_release_native as release_driver
        imports += release_driver.modules(fmt == coupled_history.PLANNED_COMPARISON_REQUEST)
    if integrated:
        imports += (predictive.ANALYTIC,)
    src = flow.Source(selected, request, adopted_digest, attachments, budget, posterior=True,
                      imports=imports, posterior_registration=ORIGINALS)
    lines, f = src.lines, src.finding
    if prediction:
        require(f["format"] == coupled_history.PREDICTION_FORMATS[fmt], flow.BINDING)
    if interval_driver:
        require(f["format"] == interval_driver.RESULT, flow.BINDING)
    q = lambda v: polygon._q(v, budget)
    band = lambda v: polygon._band(v, budget)
    wrapper, model, target = map(joint._string, (src.wrapper, src.model_id, f["target_id"]))
    lines.extend(["def study (r : Value) (docs : Materials) := do",
                  f"  let model ← docs.lookup {model}", f"  {ORIGINALS}.reconstruct (n := {len(src.axes)}) r model "
                  f"{wrapper} {target} (fun fitRequest name pin => recoverWorld fitRequest docs name pin)",
                  "def recovered := study requestValue originalValues", "abbrev Band := ℚ × ℚ",
                  "def posteriorWorld (r : Value) (docs : Materials) (name pin : String) := do",
                  f"  let fit ← {ORIGINALS}.setRequest? r", "  recoverWorld fit docs name pin",
                  "structure MassReport where", "  name : String", "  pin : String", "  evidence : Band",
                  "  event : Band", "  complement : Band", "  exactResponse : Bool", "  zeroDefect : Bool",
                  f"  errors : List (String × {polygon.INTEGRALS}.SensorErrors)", "  deriving DecidableEq",
                  f"def masses (s : {ORIGINALS}.Reconstruction) := s.worlds.map fun w =>",
                  "  (⟨w.name,w.lawPin,w.integral.masses.evidence,w.integral.masses.event,w.integral.masses.complement,",
                  "   w.exact,w.zeroDefect,w.integral.errors⟩ : MassReport)"])
    worlds, physical_events = [], []
    for i, (name, pin) in enumerate(src.laws.items()):
        world = f["histories"][name]
        label = joint._string(name)
        ids = label + " " + joint._string(pin)
        lines.append(f"def checkedWorld{i} := posteriorWorld requestValue originalValues {ids}")
        dynamics = src.trace(i, name, pin)
        if dynamics:
            proof, predicate = dynamics
            physical_events.append((proof, f"{predicate} (posteriorWorld r docs {ids})"))
        n = len(src.axes)
        claim = (f"∀ (s : {ORIGINALS}.Reconstruction), study r docs = some s → "
                 f"∀ w : {flow.ORIGINALS}.World {n}, posteriorWorld r docs {ids} = some w → "
                 f"∀ offset : (Fin {n} → ℝ) → ℝ, Measurable offset → MeasurableSet "
                 f"((fun z => {flow.ORIGINALS}.signal w.targetProbe z (w.law.trajectory z) (offset z)) ⁻¹' "
                 "Set.Icc (s.eventBand.1 : ℝ) (s.eventBand.2 : ℝ))")
        event_name = f"physicalTargetEvent{i}"
        event_predicate = f"measurableTargetEvent{i}"
        lines.extend([f"def {event_predicate} (r : Value) (docs : Materials) : Prop := {claim}",
                      f"theorem {event_name} : {event_predicate} requestValue originalValues := by",
                      "  intro s _ w _ offset measured",
                      f"  exact {flow.ORIGINALS}.canonical_event_measurable w.targetProbe offset measured s.eventBand"])
        src.audit(event_name)
        physical_events.append((event_name, f"{event_predicate} r docs"))
        graph = f"originalInstrumentGraphs{i}"
        predicate = f"instrumentGraphs{i}"
        lines.extend([
            f"def {predicate} (r : Value) (docs : Materials) : Prop :=",
            f"  ∀ w : {flow.ORIGINALS}.World {n}, posteriorWorld r docs {ids} = some w →",
            "  ∀ c ∈ w.channels, ∀ z v,",
            f"    {MEASURE}.ReadingAt w c z v ↔ {MEASURE}.OriginalReadingAt w c z v",
            f"theorem {graph} : {predicate} requestValue originalValues := by",
            "  intro w _ c _ z v", f"  exact {MEASURE}.readingAt_iff_original w c z v",
        ])
        src.audit(graph)
        physical_events.append((graph, f"{predicate} r docs"))
        sensors = f["propagated_error_bounds"][name]["channels"]

        def sensor_errors(row):
            return "⟨" + ",".join(q(row["calibrated_output"][k]) for k in
                                 ("max_abs_slope", "reduction_error", "structural_error", "calibration_discrepancy")) + "⟩"

        fields = [label, joint._string(world["dynamics"]), *(band(world[k]) for k in ("evidence", "event_mass", "complement_mass")),
                  str("target_support_closure" in world).lower(), str(world["euler_path_solves_registered_equations"]).lower(),
                  polygon._quoted_map(sensors, sensor_errors)]
        worlds.append("⟨" + ",".join(fields) + "⟩")
        split = polygon._quoted_map(sensors, lambda row: "(" + ",".join(q(row["calibrated_output"][k]) for k in
                                   ("solver_error", "chronology_error", "physical_structural_contribution")) + ")")
        lines.extend([f"def calibratedErrors{i} : Option (List (String × (ℚ × ℚ × ℚ))) := do",
                      f"  let w ← checkedWorld{i}", "  let s ← recovered",
                      f"  let world ← s.worlds.find? fun v => v.name == {label}",
                      "  world.integral.errors.mapM fun (name,e) => do",
                      "    let sensor ← w.channels.find? fun c => c.name == name",
                      "    return (name,(e.slope * sensor.probe.solverError,e.slope * sensor.probe.chronologyError,",
                      "                  e.slope * sensor.probe.structural))"])
        src.checked(f"originalCalibratedErrors{i}", f"calibratedErrors{i} = some {split}")

    priors = polygon._quoted_map(f["posteriors"], lambda r: polygon._quoted_map(r["prior"], q))
    ordered = f["format"] == coupled_history.ORDER_RESULT
    require(ordered == ("temporal_order" in f), flow.BINDING)
    order_fields = [field for _, field in coupled_history.ORDER_FIELDS] if ordered else []
    reports = polygon._quoted_map(f["posteriors"], lambda r: window._scenario(r, budget, order_fields=order_fields))
    robust = polygon._optional(f["target_event_probability_over_priors"], band)
    event = band([f["target_event"][k] for k in ("lower", "upper")])
    lines.extend([f"def publishedMasses : List MassReport := {joint._list(worlds)}",
                  "abbrev Weights := List (String × ℚ)",
                  f"def weights (s : {ORIGINALS}.Reconstruction) : List (String × Weights) :=",
                  "  s.priors.map fun (name,row) => (name,row.map fun (k,v) => (k.2,v))",
                  f"def publishedWeights : List (String × Weights) := {priors}",
                  f"def publishedReports : List (String × {polygon.MIXTURE}.ScenarioView) := {reports}",
                  f"def publishedProbability : Option Band := {robust}"])
    fields = [("registeredRequest", "recovered.map (fun s => (s.steps,s.eventBand,s.withheld)) = some "
              f"({f['steps']},{event},{flow.strings(sorted(f['withheld_channels']))})"),
              ("originalMasses", "recovered.map masses = some publishedMasses"),
              ("originalWeights", "recovered.map weights = some publishedWeights"),
              ("originalGeometry", "recovered.map (fun s => s.geometry) = some true"),
              ("originalWeightsOK", "recovered.map (fun s => s.registeredWeightsOK) = some true"),
              ("originalMassLowers", "recovered.map (fun s => s.worldMassLowersOK) = some true"),
              ("originalRadii", "recovered.map (fun s => s.zeroRadii) = some "
               + str(f["effective_sensor_and_target_radii_zero"]).lower()),
              ("originalPhysicalRadii", "recovered.map (fun s => s.physicalRadiiZero) = some "
               + str(f["physical_response_reduction_and_structural_radii_zero"]).lower()),
              ("originalKind", "recovered.bind (fun s => s.kind) = some "
               + joint._string(f["fitted_result_kind"] if prediction or fmt == coupled_history.JOINT_FORECAST_REQUEST else f["result_kind"])),
              ("originalReports", "recovered.bind (fun s => s.scenarioViews) = some publishedReports"),
              ("originalRobust", "recovered.bind (fun s => s.robust) = some publishedProbability")]
    clock_claims = _chronology(src, fields, band, q)
    for name, statement in fields:
        src.checked(name, statement)
    if windowed:
        physical_events.extend(lag_window.emit(src))
    if prediction:
        physical_events.extend(predictive.emit(src, adopted["future_reading"], integrated=integrated))
    if interval_driver:
        physical_events.extend(interval_driver.emit(src, adopted))
    if planned_release is not None:
        physical_events.extend(release_driver.emit(src, adopted, planned_release, attachments))
    original_lookup = "(posteriorWorld requestValue originalValues)"
    checks = [("momentRows", f"{PHYSICAL_MOMENTS}.worldChecks s {original_lookup}"),
              ("meanReports", f"{MOMENT_BOUNDS}.meansOK s.study"),
              ("worldWeights", f"{WORLD_WEIGHTS}.worldWeightsOK s")]
    conclusions = ["s.physicalPosteriorSound (posteriorWorld r docs)",
                   f"{PHYSICAL_MOMENTS}.MeansSound s (posteriorWorld r docs)",
                   f"{WORLD_WEIGHTS}.WorldWeightsSound s (posteriorWorld r docs)"]
    proofs = [f"{PHYSICAL_MIXTURE}.reconstructed_physical_posterior parsed geometry weights lowers",
              f"{PHYSICAL_MOMENTS}.reconstructed_physical_means parsed geometry weights lowers momentRows meanReports",
              f"{WORLD_WEIGHTS}.reconstructed_world_weights parsed geometry weights lowers worldWeights"]
    if ordered:
        checks.append(("orderRows", f"s.worldOrderChecks {original_lookup}"))
        conclusions.append("s.physicalOrderSound (posteriorWorld r docs)")
        proofs.append(f"{PHYSICAL_ORDER}.reconstructed_physical_order parsed geometry weights orderRows")
    for name, expr in checks:
        src.checked(f"checked_{name}", f"recovered.map (fun s => {expr}) = some true")
    lines.extend([
        "def physicalPosteriorClaim (r : Value) (docs : Materials) : Prop :=",
        f"  ∀ s : {ORIGINALS}.Reconstruction, study r docs = some s → " + " ∧ ".join(conclusions),
        "theorem physicalPosteriorFromOriginals : physicalPosteriorClaim requestValue originalValues := by",
        "  intro s hs", "  change recovered = some s at hs",
        "  have geometry : s.geometry = true := by simpa [hs] using originalGeometry",
        "  have weights : s.registeredWeightsOK = true := by simpa [hs] using originalWeightsOK",
        "  have lowers : s.worldMassLowersOK = true := by simpa [hs] using originalMassLowers",
        *(f"  have {name} : {expr} = true := by simpa [hs] using checked_{name}" for name, expr in checks),
        f"  cases hm : originalValues.lookup {model} with",
        "  | none => simp [recovered,study,hm] at hs",
        "  | some model =>",
        f"    have parsed : {ORIGINALS}.reconstruct (n := {len(src.axes)}) requestValue model {wrapper} {target}",
        "      (fun fit name pin => recoverWorld fit originalValues name pin) = some s := by",
        "      simpa [recovered,study,hm] using hs",
        "    exact ⟨" + ", ".join(proofs) + "⟩",
    ])
    src.audit("physicalPosteriorFromOriginals")
    physical_events.append(("physicalPosteriorFromOriginals", "physicalPosteriorClaim r docs"))
    soundness = [("conditionalBounds", "conditionalSound", "conditional_sound"),
                 ("allPriorBounds", "robustSound", "robust_sound")]
    if ordered:
        soundness.extend([("conditionalOrderBounds", "orderSound", "order_sound"),
                          ("allPriorOrderBounds", "orderBoundsSound", "order_bounds_sound")])
    for name, predicate, theorem in soundness:
        statement = f"∀ s : {ORIGINALS}.Reconstruction, recovered = some s → s.{predicate}"
        lines.extend([f"theorem {name} : {statement} := by", "  intro s h", f"  apply s.{theorem}",
                      "  simpa [h] using originalWeightsOK"])
        src.audit(name)
        fields.append((name, "(" + statement + ")"))
    if ordered and (label := f["temporal_order"]["almost_sure_relation"]) is not None:
        named = joint._string(label)
        statement = (f"∀ s : {ORIGINALS}.Reconstruction, recovered = some s → "
                     f"∃ d : SciCert.UQ.CalibratedPosteriorBounds.Direction, {ORIGINALS}.relationNames[d.index]? = some {named} ∧ "
                     f"∀ (name : String) (p : {polygon.MIXTURE}.Prior), s.priors.lookup name = some p → "
                     "∀ a b : String → ℝ, s.orderMassBounds d a b → 0 < s.trueMass p a + s.trueMass p b → "
                     "s.trueMass p a / (s.trueMass p a + s.trueMass p b) = 1")
        lines.extend(["theorem publishedRelationProbabilityOne : " + statement + " := by", "  intro s h",
                      "  have weights : s.registeredWeightsOK = true := by simpa [h] using originalWeightsOK",
                      f"  exact s.relation_probability_one weights {named} (by simpa [h] using originalOrderRelation)"])
        src.audit("publishedRelationProbabilityOne")
        fields.append(("publishedRelationProbabilityOne", "(" + statement + ")"))
    src.finish("originalCoupledPosterior", [(name, statement.replace("recovered", "(study r docs)", 1))
                                            for name, statement in fields] + clock_claims + physical_events)
    return lines.source(), src.audits, f, selected.module_lock_sha256


def certify_rendered(source, *, binding, adopted_digest, installation, proof_path, budget, code, audits, finding, lock,
                     planned_release=False):
    modules = list(dict.fromkeys([*flow.MODULES, *polygon.MODULES, window.RATIOS, STUDY, STUDY_BOUNDS, ORIGINALS,
                                  DOMAIN, PRIOR, MEASURE, PHYSICAL_MIXTURE, MOMENT_BOUNDS, MOMENT_MEASURE,
                                  PHYSICAL_MOMENTS, ORDER_MEASURE, PHYSICAL_ORDER, WORLD_WEIGHTS]))
    methods = list(dict.fromkeys([*flow.METHODS, *polygon.METHODS, flow.ORIGINALS + ".canonical_event_measurable",
                                  DOMAIN + ".domain_fits_iff", PRIOR + ".original_prior_integral",
                                  MEASURE + ".original_prior_map", MEASURE + ".original_prior_probability",
                                  MEASURE + ".readingAt_iff_original",
                                  MEASURE + ".original_world_masses", MEASURE + ".original_evidence_partition",
                                  STUDY + ".Study.normalizer_encloses", PHYSICAL_MIXTURE + ".reconstructed_physical_posterior",
                                  MOMENT_BOUNDS + ".named_mean_encloses", MOMENT_MEASURE + ".verify_sound",
                                  PHYSICAL_MOMENTS + ".reconstructed_physical_means", WORLD_WEIGHTS + ".reconstructed_world_weights",
                                  window.RATIOS + ".scenario_target_encloses",
                                  window.RATIOS + ".scenario_target_point", ORIGINALS + ".recorded_integral",
                                  ORIGINALS + ".original_sensor_error",
                                  ORIGINALS + ".Reconstruction.conditional_sound", ORIGINALS + ".Reconstruction.robust_sound"]))
    if finding["format"] == coupled_history.ORDER_RESULT:
        methods.extend([ORDER_MEASURE + ".integrate_uniform_order", PHYSICAL_ORDER + ".reconstructed_physical_order",
                        window.RATIOS + ".scenario_order_encloses", STUDY + ".Study.order_sound",
                        *(ORIGINALS + "." + m for m in ("original_order_lag", "original_lag_value", "first_before_iff",
                                                        "tie_iff", "original_strict_integral", "original_tie_integral",
                                                        "reverse_lag", "Reconstruction.relation_probability_one",
                                                        "Reconstruction.relation_sound", "Reconstruction.order_sound",
                                                        "Reconstruction.order_bounds_sound"))])
    helpers = (*flow.HELPERS, flow, window, affine_history_integrals, bounded_affine_history_integrals,
               calibrated_proxy_integrals, calibrated_proxy_posterior, continuous_history, physical_history_posterior,
               affine_polygon, triangular_envelopes)
    prediction = finding["format"] in coupled_history.PREDICTION_FORMATS.values()
    interval_driver = _interval_driver(finding["format"])
    integrated = finding["format"] == coupled_history.INTEGRATED_RESULT
    windowed = finding["format"] == coupled_history.LAG_WINDOW_RESULT
    if windowed:
        from . import coupled_lag_window_native as lag_window
        from scicert.evidence import coupled_lag_posterior
        modules.extend(lag_window.MODULES)
        methods.extend(lag_window.METHODS)
        helpers += (lag_window, coupled_lag_posterior)
    hierarchical = finding["format"] in coupled_history.CHRONOLOGY_FORMATS.values()
    component = finding["format"] == coupled_history.COMPONENT_RESULT
    modes = finding["format"] in coupled_history.MODE_ROSTER_RESULTS
    forecast = finding["format"] in coupled_history.CHRONOLOGY_FORECAST_RESULTS
    joint_forecast = finding["format"] == coupled_history.CHRONOLOGY_JOINT_RESULT
    mode_claims = {}
    if hierarchical:
        from . import coupled_chronology_native as hierarchy
        from scicert.evidence import coupled_chronology_mixture, coupled_lag_posterior
        require(f"{flow.NAMESPACE}.{hierarchy.INSTRUMENT_PINS_AUDIT}" in audits, hierarchy.BINDING)
        modules.extend(hierarchy.MODULES)
        methods.extend(hierarchy.METHODS)
        helpers += (hierarchy, coupled_chronology_mixture, coupled_lag_posterior)
        if finding["format"] in (coupled_history.CHRONOLOGY_RESULT, coupled_history.CHRONOLOGY_FORECAST_RESULT):
            from . import calibration_chronology_cells_native as cells

            require(f"{flow.NAMESPACE}.{cells.AUDIT}" in audits, cells.BINDING)
            modules.append(cells.MODULE)
            methods.extend(cells.METHODS)
            helpers += (cells, cells.evidence, cells.mixture)
            mode_claims["original_normalized_chronology_window_cells_kernel_checked"] = True
        if component or modes:
            from . import coupled_component_native
            from scicert.evidence import coupled_component_posterior
            original_parser = 0 if component else 1
            modules.extend(coupled_component_native.MODULES[original_parser:])
            methods.extend(coupled_component_native.METHODS[original_parser:])
            helpers += (coupled_component_native, coupled_component_posterior)
            if modes:
                from . import coupled_chronology_order_native as order

                methods.extend(order.METHODS)
                helpers += (order,)
                mode_claims = coupled_component_native.roster_claims(audits)
                mode_claims.update(order.claims(finding, audits))
    if joint_forecast:
        from . import calibration_chronology_cells_native as cells
        from . import coupled_chronology_joint_forecast_native as joint_chronology
        from . import coupled_joint_prediction_native

        require(f"{flow.NAMESPACE}.{cells.AUDIT}" in audits, cells.BINDING)
        modules.extend((*joint_chronology.MODULES, cells.MODULE, cells.JOINT_MODULE))
        methods.extend((*joint_chronology.METHODS, *cells.METHODS, cells.JOINT_METHODS[0]))
        helpers += (joint_chronology, coupled_joint_prediction_native, cells, cells.evidence, cells.mixture)
        mode_claims.update(joint_chronology.receipt(audits))
        mode_claims["original_normalized_chronology_window_cells_kernel_checked"] = True
        if "temporal_order" in finding:
            from . import coupled_chronology_order_native as order

            methods.extend(order.ORDER_METHODS)
            helpers += (order,)
            mode_claims.update(order.claims(finding, audits, labelled=False))
    if prediction or forecast:
        modules.extend(predictive.MODULES)
        methods.extend(predictive.METHODS)
        helpers += (predictive,)
    interval_claims = {}
    if interval_driver:
        modules.extend(interval_driver.MODULES)
        methods.extend(interval_driver.METHODS)
        from . import coupled_joint_prediction_native as forecasts
        helpers += (forecasts, predictive)
        if interval_driver is not forecasts:
            from scicert.evidence import measurement_context
            helpers += (interval_driver, measurement_context)
        if finding["format"] == coupled_history.COMPARISON_RESULT:
            from . import coupled_censored_native
            helpers += (coupled_censored_native,)
        if finding["format"] == coupled_history.PLANNED_COMPARISON_RESULT:
            from . import coupled_planned_native
            helpers += (coupled_planned_native,)
        interval_claims = interval_driver.receipt(audits)
    if integrated or forecast:
        from scicert.numerics import triangular_prediction_integrals
        modules.extend(predictive.ANALYTIC_MODULES)
        methods.extend(predictive.ANALYTIC_METHODS)
        helpers += (triangular_prediction_integrals,)
    if forecast:
        from . import coupled_chronology_forecast_native
        modules.extend(coupled_chronology_forecast_native.MODULES)
        methods.extend(coupled_chronology_forecast_native.METHODS)
        helpers += (coupled_chronology_forecast_native,)
        if modes:
            require(all(f"{flow.NAMESPACE}.{label}" in audits for label in coupled_chronology_forecast_native.MODE_AUDITS),
                    hierarchy.BINDING)
            require(all(f"{flow.NAMESPACE}.{label}" in audits
                        for label in (*hierarchy.WORLD_TARGET_AUDITS, *hierarchy.WORLD_RANGE_AUDITS)),
                    hierarchy.BINDING)
            methods.extend(coupled_chronology_forecast_native.MODE_METHODS)
            methods.extend(hierarchy.POSTERIOR_LAW + "." + label for label in
                           ("reconstructed_world_mixture_target", "reconstructed_world_target_range"))
            mode_claims[coupled_chronology_forecast_native.MODE_CLAIM] = True
            mode_claims[hierarchy.WORLD_TARGET_CLAIM] = True
            mode_claims[hierarchy.WORLD_RANGE_CLAIM] = True
            mode_claims[hierarchy.WORLD_RANGE_EXACT_CLAIM] = finding["world_mixture_probability_range"]["exact"]
    if planned_release:
        from scicert.evidence import planned_reading_release
        from . import coupled_planned_release_native as release_driver
        require(finding["format"] in coupled_history.PLANNED_FORMATS.values(), flow.BINDING)
        compared = finding["format"] == coupled_history.PLANNED_COMPARISON_RESULT
        modules.extend(release_driver.modules(compared))
        methods.extend(release_driver.methods(compared))
        helpers += (planned_reading_release, release_driver)
        interval_claims.update(release_driver.flags(audits, compared))
    dynamics = flow.dynamics_receipt(finding["ode_traces"])
    chains = flow.physical.inverse.chain_receipt(finding, audits, namespace=flow.NAMESPACE)
    modules, methods = flow.with_product_proofs(modules, methods, dynamics)
    if interval_driver or joint_forecast:
        from scicert.core import lean_imports
        from scicert.core.owned_library import ordered_imports
        modules = ordered_imports(installation, modules, budget)
        helpers += (lean_imports,)
    native = check_owned_source(installation, modules, methods, audits, code, proof_path, budget,
                                helpers=[Path(__file__), *(Path(m.__file__) for m in helpers)], source_limit=budget.limits.bytes)
    version = coupled_history.POSTERIOR_VERSIONS[finding["format"]]
    if hierarchical:
        return {"format": f"scicert-native-coupled-history-posterior/{version}", "binding": binding,
                **mode_claims,
                **({"original_chronology_component_selection_kernel_checked": True,
                    "original_labelled_chronology_component_posterior_kernel_checked": True,
                    "forgetting_component_recovers_fitted_posterior_kernel_checked": True} if component else {}),
                **({"original_future_reading_registration_kernel_checked": True,
                    "original_future_reading_world_masses_kernel_checked": True,
                    "original_physical_future_reading_probabilities_kernel_checked": True,
                    "integrated_future_reading_envelopes_kernel_checked": True,
                    "original_component_forecast_masses_kernel_checked": True,
                    "shared_chronology_forecast_model_exists_kernel_checked": True} if forecast else {}),
                "source_sha256": raw_digest(source), "adopted_request_sha256": adopted_digest,
                "module_lock_sha256": lock, "finding": finding, "native": native,
                "original_ode_mesh_and_probe_errors_kernel_checked": True, **dynamics, **chains,
                "original_chronology_prior_registration_kernel_checked": True,
                "original_chronology_instrument_pins_kernel_checked": True,
                "original_window_prior_probabilities_kernel_checked": True,
                "original_world_conditional_chronology_priors_kernel_checked": True,
                "canonical_shared_physical_model_exists_kernel_checked": True,
                "positive_evidence_normalized_joint_posterior_measure_kernel_checked": True,
                "original_physical_target_probability_enclosure_kernel_checked": True,
                "original_physical_world_probability_enclosures_kernel_checked": True,
                "original_normalizer_bounds_and_zero_evidence_kernel_checked": True,
                "empirical_prior_or_likelihood_validity_established": False, "digest_computation": "host SHA-256",
                "source_binding": "host scientific language admission"}
    ordered = finding["format"] == coupled_history.ORDER_RESULT
    return {"format": f"scicert-native-coupled-history-posterior/{version}",
            **interval_claims,
            **({"original_lag_window_masses_kernel_checked": True,
                "original_lag_conditional_probabilities_kernel_checked": True} if windowed else {}),
            **({"original_future_reading_registration_kernel_checked": True,
                "original_future_reading_world_masses_kernel_checked": True,
                "original_physical_future_reading_probabilities_kernel_checked": True} if prediction else {}),
            **({"integrated_future_reading_envelopes_kernel_checked": True} if integrated else {}),
            "registered_chronology_order_kernel_checked": ordered,
            "published_almost_sure_relation_kernel_checked": ordered and finding["temporal_order"]["almost_sure_relation"] is not None,
            "binding": binding, "source_sha256": raw_digest(source),
            "adopted_request_sha256": adopted_digest, "module_lock_sha256": lock, "finding": finding, "native": native,
            "original_ode_mesh_and_probe_errors_kernel_checked": True, "calibrated_polygon_masses_kernel_replayed": True,
            **dynamics, **chains,
            "original_physical_target_event_measurability_kernel_checked": True,
            "original_uniform_prior_evidence_and_target_masses_kernel_checked": True,
            "original_physical_target_probability_enclosure_kernel_checked": True,
            "original_normalizer_bounds_and_zero_evidence_kernel_checked": True,
            "original_physical_target_and_withheld_means_kernel_checked": True,
            "original_physical_world_probability_enclosures_kernel_checked": True,
            "original_physical_order_probability_enclosures_kernel_checked": ordered,
            "prior_conditional_probabilities_and_means_kernel_checked": True,
            "event_probability_encloses_mixtures_within_original_mass_bounds": True,
            "complete_posterior_measure_correspondence_established": False,
            "empirical_prior_or_likelihood_validity_established": False, "digest_computation": "host SHA-256",
            "source_binding": "host scientific language admission"}
